import Leanify.Elab
import Leanify.Wording

/-! # Compiling an article

`compileArticle` reads the complete source: preamble macros, the document body,
its sentences and environments. Every sentence is either compiled (definitions
and claims) or kept as prose with the reason it has no reading. A sentence is
compiled entirely or not at all. Citations become premises: a proof sentence may
use earlier sentences of its proof and the results cited so far in that proof.
A result whose proof compiled completely has the proof's sentences (and their
citations) as its premises: this is the closing step of the proof. -/
namespace Leanify
open Grammar Elab

structure ProofInfo where
  env : Nat
  proves : Codes
  steps : List Nat
  cites : List Nat
  complete : Bool
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

structure Doc where
  globs : List Glob
  values : List Tm
  claims : List Claim
  sentences : List (Context × Nat × Nat)
  outcomes : List Outcome
  labels : List (Codes × List Nat)
  proofs : List ProofInfo
  /-- Names of definitions introduced by phrases rather than symbols. -/
  names : List (List Codes × Nat)
  /-- The types that the article binds (`Ty.tvar n` is the `n`-th): the letter and the
  classes that give each its notation. -/
  tyVars : List (Codes × List Ty) := []
  /-- Which definitions and which claims are about types that the article binds, themselves
  or through a definition they use (`Tm.typedVia`): their Lean statements are written by the
  translator (`Leanify.Translate`), and `denote` has no meaning for them. -/
  typedDefs : List Bool := []
  typedClaims : List Bool := []
  /-- Bibliography keys by sentence, independent of proof premises and quoted headings. -/
  attributions : List (Nat × List Codes) := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-! ## Notation templates

`We write $\mathbf E[X]$ for …` declares a notation: later formulas that match the
template are read as what it stands for. A template is a list of fixed tokens and
arguments: the variables of the template that also occur in what it stands for.
An argument between fixed tokens is everything up to the next fixed token (as
for delimited TeX macros); an argument at the start or end is one atom (a symbol
or a group, with its sub- and superscripts). Matching is on the tokens of the
formulas, before they are parsed. -/

namespace Notation

def opens : Tok → Bool
  | .lbrace | .msym 40 | .msym 91 | .begin _ => true
  | _ => false

def closes : Tok → Bool
  | .rbrace | .msym 41 | .msym 93 | .finish _ => true
  | _ => false

/-- A balanced group starting with an opening token: the group and the rest. -/
def group : Nat → Nat → List PTok → List PTok → Option (List PTok × List PTok)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | f + 1, d, acc, t :: ts =>
    if opens t.tok then group f (d + 1) (t :: acc) ts
    else if closes t.tok then
      if d ≤ 1 then some ((t :: acc).reverse, ts) else group f (d - 1) (t :: acc) ts
    else group f d (t :: acc) ts

/-- One token or a group. -/
def unit (ts : List PTok) : Option (List PTok × List PTok) :=
  match ts with
  | t :: rest =>
    if opens t.tok then group (ts.length + 1) 0 [] ts
    else if closes t.tok then none
    else match t.tok with
      | .msym _ => none
      | _ => some ([t], rest)
  | [] => none

/-- Sub- and superscripts and primes after an atom. -/
def scripts : Nat → List PTok → List PTok → List PTok × List PTok
  | 0, acc, ts => (acc, ts)
  | f + 1, acc, t :: ts =>
    if t.tok == .msym 95 || t.tok == .msym 94 then
      match unit ts with
      | some (u, r) => scripts f (acc ++ [t] ++ u) r
      | none => (acc, t :: ts)
    else if t.tok == .msym 39 then scripts f (acc ++ [t]) ts
    else (acc, t :: ts)
  | _ + 1, acc, [] => (acc, [])

/-- An atom with none, one, two, … of the scripts after it: each with the rest. -/
def scriptSteps : Nat → List PTok → List PTok → List (List PTok × List PTok)
  | 0, acc, ts => [(acc, ts)]
  | f + 1, acc, ts => (acc, ts) :: (match ts with
    | t :: r =>
      if t.tok == .msym 95 || t.tok == .msym 94 then
        match unit r with
        | some (u, r') => scriptSteps f (acc ++ [t] ++ u) r'
        | none => []
      else if t.tok == .msym 39 then scriptSteps f (acc ++ [t]) r
      else []
    | [] => [])

/-- A symbol (with a font: `\mathbf{x}`, `\mathcal P`, or the digits of a number) or a
group, without its scripts. -/
def atomBase (ts : List PTok) : Option (List PTok × List PTok) :=
  match ts with
  | t :: r =>
    match t.tok with
    | .cmd n => if Math.wFonts.contains n then (unit r).map fun (u, r') => (t :: u, r') else some ([t], r)
    | .mnum _ =>
      let ds := r.takeWhile fun p => match p.tok with | .mnum _ => true | _ => false
      some (t :: ds, r.drop ds.length)
    | _ => unit ts
  | [] => none

/-- An atom: a symbol or a group (`atomBase`), with its scripts. -/
def atom (ts : List PTok) : Option (List PTok × List PTok) := do
  let (base, rest) ← atomBase ts
  some (scripts (rest.length + 1) base rest)

/-- The shortest nonempty balanced prefix before a token `stop` outside groups. -/
def delimited (stop : Tok) : Nat → Nat → List PTok → List PTok → Option (List PTok × List PTok)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | f + 1, d, acc, t :: ts =>
    if d == 0 && t.tok == stop && !acc.isEmpty then some (acc.reverse, t :: ts)
    else if opens t.tok then delimited stop f (d + 1) (t :: acc) ts
    else if closes t.tok then (if d == 0 then none else delimited stop f (d - 1) (t :: acc) ts)
    else delimited stop f d (t :: acc) ts

def sameToks (a b : List PTok) : Bool := a.map (·.tok) == b.map (·.tok)

/-- Bind argument `k` (an argument used twice must match the same tokens). -/
def bind (k : Nat) (arg : List PTok) (acc : List (Nat × List PTok)) : Option (List (Nat × List PTok)) :=
  match acc.lookup k with
  | some old => if sameToks old arg then some acc else none
  | none => some ((k, arg) :: acc)

/-- Match the items of a template at the start of the tokens. -/
def matchItems : Nat → List TItem → List PTok → List (Nat × List PTok) →
    Option (List (Nat × List PTok) × List PTok)
  | 0, _, _, _ => none
  | _ + 1, [], ts, acc => some (acc, ts)
  -- an argument in a subscript or a superscript is one token or one group, as in TeX:
  -- `r_k^{1/k}` is `r_k` to the power `1/k`
  | f + 1, .fixed t :: .slot k :: is, u :: ts, acc =>
    if u.tok != t then none
    else if t == .msym 95 || t == .msym 94 then do
      let (arg, r) ← unit ts
      matchItems f is r (← bind k arg acc)
    else matchItems f (.slot k :: is) ts acc
  | f + 1, .fixed t :: is, u :: ts, acc => if u.tok == t then matchItems f is ts acc else none
  | _ + 1, .fixed _ :: _, [], _ => none
  | f + 1, .slot k :: .fixed t :: is, ts, acc => do
    let (arg, r) ← delimited t (ts.length + 1) 0 [] ts
    matchItems f (.fixed t :: is) r (← bind k arg acc)
  | f + 1, .slot k :: is, ts, acc => do
    let (arg, r) ← atom ts
    matchItems f is r (← bind k arg acc)

/-- Match a template at the start of the tokens; a first argument is an atom. -/
def matchAt (pat : List TItem) (ts : List PTok) : Option (List (Nat × List PTok) × List PTok) :=
  let f := pat.length + ts.length + 2
  match pat with
  -- `x^+` with the argument `x`: the symbol before the script, with as few of its own
  -- scripts as the notation leaves (`x_1^+` is `x_1` with the script `^+`)
  | .slot k :: .fixed t :: rest =>
    if t == .msym 95 || t == .msym 94 then do
      let (base, r) ← atomBase ts
      (scriptSteps (r.length + 1) base r).findSome? fun (arg, r') =>
        matchItems f (.fixed t :: rest) r' [(k, arg)]
    else do
      let (arg, r) ← atom ts
      matchItems f (.fixed t :: rest) r [(k, arg)]
  | .slot k :: rest => do
    let (arg, r) ← atom ts
    matchItems f rest r [(k, arg)]
  | _ => matchItems f pat ts []

/-- The tokens of what a template stands for, with the arguments put in (an
argument of several tokens in braces). -/
def substitute (repl : List TItem) (args : List (Nat × List PTok)) (pos : Nat) : List PTok :=
  repl.flatMap fun it => match it with
    | .fixed t => [⟨t, pos, true⟩]
    | .slot k =>
      match args.lookup k with
      | some [p] => [p]
      | some ps => ⟨.lbrace, pos, true⟩ :: ps ++ [⟨.rbrace, pos, true⟩]
      | none => []

/-- Which tokens are part of a name set in a font (`\mathrm{Bin}`, `\mathcal P`):
those are never arguments. -/
def fontMask : Nat → List Tok → List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, .cmd n :: .lbrace :: ts =>
    if Math.wFonts.contains n then
      let body := ts.takeWhile (· != .rbrace)
      false :: List.replicate (body.length + 2) true ++ fontMask f (ts.drop (body.length + 1))
    else false :: fontMask f (.lbrace :: ts)
  | f + 1, .cmd n :: t :: ts =>
    if Math.wFonts.contains n then false :: true :: fontMask f ts else false :: fontMask f (t :: ts)
  | f + 1, _ :: ts => false :: fontMask f ts

/-- What a notation stands for, with each bound variable among `clash` renamed to a
letter that is not `used` (none if the letters run out). -/
def renameBound : List Tok → List Tok → List TItem → Option (List TItem)
  | [], _, repl => some repl
  | b :: bs, used, repl =>
    let letters : List Tok := ((List.range 26).map fun i => Tok.mvar (122 - i)) ++
      (List.range 26).map fun i => Tok.mvar (90 - i)
    match letters.find? (!used.contains ·) with
    | some fresh =>
      -- (not the letter of a name set in a font: `\mathcal{C}`)
      let toks : List Tok := repl.map fun it => match it with | .fixed u => u | .slot _ => .par
      let mask := fontMask (toks.length + 1) toks ++ List.replicate toks.length false
      renameBound bs (fresh :: used) ((repl.zip mask).map fun (it, inFont) =>
        if !inFont && it == .fixed b then .fixed fresh else it)
    | none => none

/-- Marks a notation that was not applied, before the variable it would capture. -/
def captureMark : Tok := .cmd w!"@captured"

/-- Two visible conventions match the same notation but give different readings. -/
def conflictMark : Tok := .cmd w!"@notationConflict"

/-- Replace every match of a template in the formulas of a token list. -/
def rewrite (tpl : Template) : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    if !t.math then t :: rewrite tpl f ts else
    match matchAt tpl.pat (t :: ts) with
    | some (args, rest) =>
      if rest.length < ts.length + 1 then
        -- an argument that uses a variable the notation binds: the bound variable gets
        -- another letter, so that it does not capture the argument's (`\ell_\beta(\beta(C))`
        -- with `\ell_A(x)` for `\min\{R(C) : …, A(C)=x\}`)
        let clash := tpl.binds.filter fun b => args.any fun (_, ps) => ps.any (·.tok == b)
        let used : List Tok := (t :: ts).map (·.tok) ++ tpl.repl.filterMap fun it =>
          match it with | .fixed u => some u | .slot _ => none
        match renameBound clash used tpl.repl with
        | some repl => substitute repl args t.pos ++ rewrite tpl f rest
        | none =>
          match args.findSome? fun (_, ps) => ps.find? fun p => tpl.binds.contains p.tok with
          | some p => ⟨captureMark, t.pos, true⟩ :: { p with pos := t.pos } :: t :: rewrite tpl f ts
          | none => substitute tpl.repl args t.pos ++ rewrite tpl f rest
      else t :: rewrite tpl f ts
    | none => t :: rewrite tpl f ts

/-- The variable of a notation that an argument would capture, if `rewrite` marked one. -/
def captured : List PTok → Option Tok
  | [] => none
  | a :: rest => if a.tok == captureMark then rest.head?.map (·.tok) else captured rest

/-- The labelled displays of a sentence: each label with the display's tokens
(without its labels and its final punctuation). -/
def labelledDisplays : Nat → List PTok → List (Codes × List PTok) → List (Codes × List PTok)
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | f + 1, t :: ts, acc =>
    match t.tok with
    | .begin e =>
      if Lex.wDisplayEnvs.contains e then
        let body := ts.takeWhile (fun p => p.tok != .finish e)
        let labels := body.filterMap fun p => match p.tok with | .ref .label l => some l | _ => none
        let clean := body.filter fun p => match p.tok with | .ref .label _ => false | _ => true
        let clean := (clean.reverse.dropWhile fun p => p.tok == .msym 44 || p.tok == .msym 46).reverse
        let span := t :: clean ++ [⟨.finish e, t.pos, t.math⟩]
        labelledDisplays f (ts.drop (body.length + 1)) (labels.map (·, span) ++ acc)
      else labelledDisplays f ts acc
    | _ => labelledDisplays f ts acc

/-- `satisfying \eqref{l}`: the display `l` in place of the reference. Also `satisfies
\eqref{l}`, `\eqref{l} holds` (`is satisfied`, `is true`: the display alone, `Suppose that
\eqref{l} holds.` is `Suppose that DISPLAY.`), and `assume|suppose [that] \eqref{l}`. A
reference after other words (`by \eqref{l}`, `in \eqref{l}`) names the display and is left. -/
def expandRefs (ds : List (Codes × List PTok)) : Nat → List PTok → List PTok
  | 0, ts => ts
  | f + 1, a :: b :: rest =>
    let isW (p : PTok) (ws : List Codes) : Bool := !p.math && (match p.tok with
      | .word v => ws.contains (Grammar.lower v)
      | _ => false)
    let spanAt (l : Codes) (pos : Nat) : Option (List PTok) := (ds.lookup l).map fun span => span.map fun p => { p with pos := pos }
    -- (`\eqref{l} holds`: the words after the reference that only say that it holds)
    let holds (r : List PTok) : Option (List PTok) := match r with
      | x :: r1 =>
        if isW x [w!"holds", w!"hold"] then some r1
        else if isW x [w!"is", w!"are"] then (match r1 with
          | y :: r2 => if isW y [w!"satisfied", w!"true", w!"valid", w!"fulfilled"] then some r2 else none
          | [] => none)
        else none
      | [] => none
    match a.tok, b.tok with
    | .word _, .ref .eqref l =>
      if isW a [w!"satisfying", w!"satisfies", w!"satisfy"] then
        match spanAt l b.pos with
        | some span => a :: span ++ expandRefs ds f rest
        | none => a :: expandRefs ds f (b :: rest)
      else match holds rest, spanAt l b.pos with
        | some r, some span => a :: span ++ expandRefs ds f r
        | _, sp =>
          if isW a [w!"assume", w!"suppose", w!"assuming", w!"that"] then
            match sp with
            | some span => a :: span ++ expandRefs ds f rest
            | none => a :: expandRefs ds f (b :: rest)
          else a :: expandRefs ds f (b :: rest)
    | .ref .eqref l, _ =>
      -- (a sentence that begins with the reference: `\eqref{l} holds for …`)
      match holds (b :: rest), spanAt l a.pos with
      | some r, some span => span ++ expandRefs ds f r
      | _, _ => a :: expandRefs ds f (b :: rest)
    | _, _ => a :: expandRefs ds f (b :: rest)
  | _ + 1, ts => ts

/-- The formulas and displays of a sentence, each as its tokens. -/
def mathSegs : List PTok → List PTok → Bool → List (List PTok) → List (List PTok)
  | [], cur, inM, acc => (if inM then cur.reverse :: acc else acc).reverse
  | t :: ts, cur, inM, acc =>
    match t.tok with
    | .mopen => mathSegs ts [] true acc
    | .mclose => mathSegs ts [] false (cur.reverse :: acc)
    | .begin e =>
      if Lex.wDisplayEnvs.contains e then mathSegs ts [] true acc
      else mathSegs ts (if inM then t :: cur else cur) inM acc
    | .finish e =>
      if Lex.wDisplayEnvs.contains e then mathSegs ts [] false (cur.reverse :: acc)
      else mathSegs ts (if inM then t :: cur else cur) inM acc
    | _ => mathSegs ts (if inM then t :: cur else cur) inM acc

/-- The letter of a symbol with a subscript that a formula defines (`h_t(u,v)\coloneqq …`). -/
def definedLetter : List PTok → Option Nat
  | a :: b :: rest =>
    match a.tok, b.tok with
    | .mvar ch, .msym 95 => if rest.any (·.tok == .cmd w!"coloneqq") then some ch else none
    | _, _ => none
  | _ => none

/-- All templates, in order, three times (a notation may use an earlier one). -/
def rewriteAll (tpls : List Template) (ts : List PTok) : List PTok :=
  if tpls.isEmpty then ts else
  -- Check only the templates in scope. Mark a conflict where the notation is
  -- used, including inside the expansion of another notation.
  let rules := tpls.map fun t =>
    if tpls.any (fun u => u.pat == t.pat && (u.repl != t.repl || u.binds != t.binds)) then
      { t with repl := [.fixed conflictMark], binds := [] }
    else t
  let pass (ts : List PTok) := rules.foldl (fun acc tpl => rewrite tpl (acc.length + 1) acc) ts
  pass (pass (pass ts))

/-- The formulas of a sentence, in order (the tokens between `$…$`). -/
def formulas : Nat → List PTok → List (List PTok) → List (List PTok)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | f + 1, t :: ts, acc =>
    if t.tok == .mopen then
      let body := ts.takeWhile (·.tok != .mclose)
      formulas f (ts.drop (body.length + 1)) (body :: acc)
    else formulas f ts acc

/-- A token that may be an argument: a letter or a command that is not a font. -/
def slotTok : Tok → Bool
  | .mvar _ => true
  | .cmd n => !Math.wFonts.contains n
  | _ => false

/-- Items of tokens, given the argument tokens (font-set names stay fixed). -/
def items (args : List Tok) (ts : List Tok) : List TItem :=
  (ts.zip (fontMask (ts.length + 1) ts ++ List.replicate ts.length false)).map fun (t, fixed) =>
    if fixed then .fixed t else
    match args.idxOf? t with
    | some k => if k < args.length then .slot k else .fixed t
    | none => .fixed t

/-- A template from a pattern and what it stands for: the arguments are the
letters and commands of the pattern that occur in `repl`, numbered by first
occurrence. -/
def template (pat repl : List PTok) : Template :=
  let ptoks := pat.map (·.tok)
  let free := (ptoks.zip (fontMask (ptoks.length + 1) ptoks ++ List.replicate ptoks.length false)).filterMap
    fun (t, fixed) => if fixed then none else some t
  let args := (free.filter fun t => slotTok t && repl.any (·.tok == t)).eraseDups
  { pat := items args ptoks, repl := items args (repl.map (·.tok)) }

/-- The sentence declares a notation (`We write …`): its own formulas are not rewritten. -/
def declares (ts : List PTok) : Bool :=
  let ws := ts.filterMap fun p => match p.tok with | .word w => some (Grammar.lower w) | _ => none
  ws.take 2 == [w!"we", w!"write"] || ws.take 3 == [w!"let", w!"us", w!"write"]

/-- The first occurrence of `seg` in `ts`: the tokens before it and after it. -/
def splitAt (seg : List MTok) : Nat → List MTok → List MTok → Option (List MTok × List MTok)
  | 0, _, _ => none
  | _ + 1, [], acc => if seg.isEmpty then some (acc.reverse, []) else none
  | f + 1, t :: ts, acc =>
    if !seg.isEmpty && (t :: ts).take seg.length == seg then some (acc.reverse, (t :: ts).drop seg.length)
    else splitAt seg f ts (t :: acc)

/-- An argument in braces is its contents. -/
def unbrace (arg : List MTok) : List MTok :=
  match arg with
  | .lb :: r => if r.getLast? == some .rb then r.dropLast else arg
  | _ => arg

/-- The arguments after the first fixed piece: each runs up to the next piece; the
last piece ends the formula. -/
def splitRest : Nat → List (List MTok) → List MTok → List (List MTok) → Option (List (List MTok))
  | 0, _, _, _ => none
  | _ + 1, [], rest, acc => if rest.isEmpty then some acc.reverse else none
  | _ + 1, [last], rest, acc =>
    if rest.length ≤ last.length then none else
    let arg := rest.take (rest.length - last.length)
    if rest.drop arg.length != last then none else some (unbrace arg :: acc).reverse
  | f + 1, s :: ss, rest, acc =>
    match splitAt s (rest.length + 1) rest [] with
    | some (arg, r) => if arg.isEmpty then none else splitRest f ss r (unbrace arg :: acc)
    | none => none

/-- The arguments of a formula with fixed pieces `segs` (`$C^v$` against `$C^{m+4}$`). -/
def splitSegs (segs : List (List MTok)) (u : List MTok) : Option (List (List MTok)) :=
  match segs with
  | [] => none
  | s0 :: more =>
    if u.take s0.length != s0 then none else splitRest (more.length + 1) more (u.drop s0.length) []

/-- The ending of an ordinal after a formula (`$n$th`, also written `$n$-th`). -/
def ordinalSuffix (w : Codes) : Bool := w == w!"th" || w == w!"st" || w == w!"nd" || w == w!"rd"

/-- Whether a phrase and the chunks begin with two words of different first letters, with a word
and a formula, or a word and nothing: no reading of the phrase starts there. Nearly every phrase
of the vocabulary is told so at every place of a sentence, and the kernel's audit then compares
no words. -/
def startsApart : Phrase → List Chunk → Bool
  | .w (a :: _) :: _, .w (b :: _) :: _ => !Nat.beq a b
  | .w _ :: _, .m _ :: _ => true
  | .w _ :: _, [] => true
  | _, _ => false

/-- `matchSlots`, whatever the phrase and the chunks begin with. -/
def matchSlotsGo : Phrase → List Chunk → List (List MTok) → Option (List (List MTok))
  | [], [], acc => some acc.reverse
  | .w [45] :: ps, .p 45 :: cs, acc => matchSlotsGo ps cs acc
  | .w [44] :: ps, .p 44 :: cs, acc => matchSlotsGo ps cs acc
  | .w [47] :: ps, .p 47 :: cs, acc => matchSlotsGo ps cs acc
  | .w w :: ps, .p 45 :: .w v :: cs, acc => if v == w && ordinalSuffix w then matchSlotsGo ps cs acc else none
  | .w w :: ps, .w v :: cs, acc => if v == w then matchSlotsGo ps cs acc else none
  | .m t :: ps, .m u :: cs, acc => if t == u then matchSlotsGo ps cs acc else none
  | .f segs :: ps, .m u :: cs, acc => do
    let args ← splitSegs segs u
    matchSlotsGo ps cs (args.reverse ++ acc)
  | .v :: ps, .m u :: cs, acc => matchSlotsGo ps cs (u :: acc)
  | _, _, _ => none

/-- The variables of a phrase, in order, as formulas of the sentence. -/
def matchSlots (ps : Phrase) (cs : List Chunk) (acc : List (List MTok)) : Option (List (List MTok)) :=
  match startsApart ps cs with
  | true => none
  | false => matchSlotsGo ps cs acc

/-- `matchPrefix`, whatever the phrase and the chunks begin with. -/
def matchPrefixGo : Phrase → List Chunk → List (List MTok) → Option (List (List MTok) × List Chunk)
  | [], cs, acc => some (acc.reverse, cs)
  | .w [45] :: ps, .p 45 :: cs, acc => matchPrefixGo ps cs acc
  | .w [44] :: ps, .p 44 :: cs, acc => matchPrefixGo ps cs acc
  | .w [47] :: ps, .p 47 :: cs, acc => matchPrefixGo ps cs acc
  | .w w :: ps, .p 45 :: .w v :: cs, acc => if v == w && ordinalSuffix w then matchPrefixGo ps cs acc else none
  | .w w :: ps, .w v :: cs, acc => if v == w then matchPrefixGo ps cs acc else none
  | .m t :: ps, .m u :: cs, acc => if t == u then matchPrefixGo ps cs acc else none
  | .f segs :: ps, .m u :: cs, acc => do
    let args ← splitSegs segs u
    matchPrefixGo ps cs (args.reverse ++ acc)
  | .v :: ps, .m u :: cs, acc => matchPrefixGo ps cs (u :: acc)
  | _, _, _ => none

/-- A phrase at the start of `cs`, with the formulas of its variables and what follows
(`on $v$ vertices` against `on $n+1$ vertices and …`). -/
def matchPrefix (ps : Phrase) (cs : List Chunk) (acc : List (List MTok)) : Option (List (List MTok) × List Chunk) :=
  match startsApart ps cs with
  | true => none
  | false => matchPrefixGo ps cs acc

/-- A phrase with variables (`on $v$ vertices`, `$v\times v$`): a modifier of this kind
takes their values first. -/
def hasSlots (p : Phrase) : Bool := p.any fun i => match i with | .v | .f _ => true | _ => false

/-- `f a₁ … aₙ`, β-reduced where `f` is a closed λ without a domain (the predicate of a
modifier with variables, applied to their values and to the object). -/
def betaApply : Tm → List Tm → Tm
  | .lam _ .tt b, a :: as => betaApply (Tm.subst a 0 b) as
  | f, as => as.foldl .app f

/-- The head of a term applied to arguments, β-reduced where it is a λ without a domain, through
the guards of the arguments (`(λ m n. [m = n] I_n) x x` is `[x = x] I_x`): what a notation that
fixes or repeats arguments of a notion stands for. -/
def headBeta : Nat → Tm → Tm
  | 0, t => t
  | f + 1, .app g a =>
    match headBeta f g with
    | .lam _ .tt b => headBeta f (Tm.subst a 0 b)
    | .guard c g' => .guard c (headBeta f (.app g' a))
    | g' => .app g' a
  | f + 1, .guard c e => .guard c (headBeta f e)
  | _, t => t

/-- The types of the first `k` arguments of a predicate (its leading λs): those of the
variables of a modifier (`$v$-regular`: a number; `orthogonal to $v$`: a vector). -/
def slotTys : Nat → Tm → List Ty
  | 0, _ => []
  | k + 1, .lam t _ b => t :: slotTys k b
  | k + 1, _ => .real :: slotTys k .tt

def tokTex : Tok → Codes
  | .cmd n => [92] ++ n
  | .mvar c | .msym c | .csym c => [c]
  | .mnum n => (toString n).toList.map Char.toNat
  | .lbrace => [123]
  | .rbrace => [125]
  | _ => []

/-- TeX text of formula tokens (a font command's single argument in braces). -/
def texOf : Nat → List Tok → Codes
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, .cmd n :: t :: ts =>
    if Math.wFonts.contains n && t != .lbrace then
      [92] ++ n ++ [123] ++ tokTex t ++ [125] ++ texOf f ts
    else
      let sp : Codes := match t with | .mvar _ => [32] | _ => []
      [92] ++ n ++ sp ++ texOf f (t :: ts)
  | f + 1, t :: ts =>
    tokTex t ++ texOf f ts

/-- The symbol of a notation: its text up to its first argument, when that starts
with a command (`\mathrm{Poi}`, `\delta`, `\mathcal{P}`). -/
def symbolOf (pat : List TItem) : Option Codes :=
  let pre := pat.takeWhile fun it => match it with | .fixed _ => true | _ => false
  let toks : List Tok := pre.filterMap fun it => match it with | .fixed t => some t | _ => none
  let toks := (toks.reverse.dropWhile fun t => t == .msym 95 || t == .msym 94 || t == .msym 40).reverse
  -- (an accent before its argument, `\overline{A}`: the accent; a subscript keeps its brace,
  -- `\phi_{\mu,v}` and `\phi` being two symbols)
  let toks := match toks.reverse with
    | .lbrace :: .cmd c :: rest => (Tok.cmd c :: rest).reverse
    | _ => toks
  match toks with
  | .cmd _ :: _ =>
    let tx := texOf (toks.length + 1) toks
    if tx.length ≤ 1 then none else some (tx.drop 1)
  | _ => none

/-- The token of a variable formula `$X$` or `$\lambda$`. -/
def varTok : List MTok → Option Tok
  | [.id [c]] => some (.mvar c)
  | [.cmd n] => some (.cmd n)
  | _ => none

/-- Other wordings of what the grammar reads, as authors write them: each is replaced by
the wording of `docs/writing.md` before the sentence is read (`for any` is `for every`,
`so that` is `such that`, `one has` is `we have`). -/
def standardWords : List (List Codes × List Tok) :=
  let w (s : List Codes) : List Tok := s.map Tok.word
  [([w!"so", w!"that"], w [w!"such", w!"that"]),
   ([w!"iff"], w [w!"if", w!"and", w!"only", w!"if"]),
   ([w!"it", w!"holds", w!"that"], w [w!"we", w!"have"]),
   ([w!"we", w!"have", w!"that"], w [w!"we", w!"have"]),
   ([w!"one", w!"has"], w [w!"we", w!"have"]),
   ([w!"one", w!"gets"], w [w!"we", w!"have"]),
   ([w!"one", w!"obtains"], w [w!"we", w!"have"]),
   ([w!"as", w!"soon", w!"as"], w [w!"whenever"]),
   ([w!"and", w!"equality", w!"holds", w!"if"], w [w!"with", w!"equality", w!"if"]),
   ([w!"and", w!"equality", w!"occurs", w!"if"], w [w!"with", w!"equality", w!"if"]),
   ([w!"there", w!"is", w!"some"], w [w!"there", w!"is", w!"a"]),
   ([w!"there", w!"exists", w!"some"], w [w!"there", w!"exists", w!"a"]),
   -- (`mapping` for `map`; a `family` or a `collection` of objects is a set of them)
   ([w!"mapping"], w [w!"map"]), ([w!"mappings"], w [w!"maps"]),
   ([w!"family", w!"of"], w [w!"set", w!"of"]), ([w!"families", w!"of"], w [w!"sets", w!"of"]),
   ([w!"collection", w!"of"], w [w!"set", w!"of"]), ([w!"collections", w!"of"], w [w!"sets", w!"of"]),
   ([w!"be", w!"two"], w [w!"be"]), ([w!"be", w!"three"], w [w!"be"]), ([w!"be", w!"four"], w [w!"be"])]

/-- The tokens of a group of a formula up to its closing brace (the opening one read), and
those after it. -/
def groupBody : Nat → Nat → List PTok → List PTok → Option (List PTok × List PTok)
  | 0, _, _, _ => none
  | _ + 1, _, [], _ => none
  | f + 1, d, t :: ts, acc =>
    if t.tok == .rbrace then (if d == 0 then some (acc.reverse, ts) else groupBody f (d - 1) ts (t :: acc))
    else if t.tok == .lbrace then groupBody f (d + 1) ts (t :: acc)
    else groupBody f d ts (t :: acc)

/-- The tokens of a group before and after its `\choose` (at the depth of the group). -/
def splitChoose : Nat → Nat → List PTok → List PTok → Option (List PTok × List PTok)
  | 0, _, _, _ => none
  | _ + 1, _, [], _ => none
  | f + 1, d, t :: ts, acc =>
    if d == 0 && t.tok == .cmd w!"choose" then some (acc.reverse, ts)
    else if t.tok == .lbrace then splitChoose f (d + 1) ts (t :: acc)
    else if t.tok == .rbrace then splitChoose f (d - 1) ts (t :: acc)
    else splitChoose f d ts (t :: acc)

/-- `{n \choose k}` as `\binom{n}{k}`. -/
def chooseBinom : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    if t.tok == .lbrace then
      match groupBody (ts.length + 1) 0 ts [] with
      | some (inner, rest) =>
        match splitChoose (inner.length + 1) 0 inner [] with
        | some (a, b) =>
          let mk (k : Tok) : PTok := ⟨k, t.pos, t.math⟩
          [mk (.cmd w!"binom"), mk .lbrace] ++ chooseBinom f a ++ [mk .rbrace, mk .lbrace] ++ chooseBinom f b ++
            [mk .rbrace] ++ chooseBinom f rest
        | none => t :: chooseBinom f ts
      | none => t :: chooseBinom f ts
    else t :: chooseBinom f ts

/-- `{\mathcal{G}}` (as `{\cal G}` is lexed) as `\mathcal{G}`: braces around one letter in a
font are no group. -/
def unbraceFont : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    match t.tok, ts with
    | .lbrace, c :: o :: x :: cl :: cl2 :: rest =>
      let font := match c.tok with
        | .cmd n => [w!"mathcal", w!"mathbb", w!"mathbf", w!"mathfrak", w!"mathscr", w!"mathit", w!"mathrm", w!"mathsf"].contains n
        | _ => false
      let letter := match x.tok with | .mvar _ => true | _ => false
      if font && o.tok == .lbrace && letter && cl.tok == .rbrace && cl2.tok == .rbrace then
        c :: o :: x :: cl :: unbraceFont f rest
      else t :: unbraceFont f ts
    | _, _ => t :: unbraceFont f ts

/-- A token that is a relation of the formula grammar (`=`, `<`, `\le`, `\subseteq`, …). -/
def relationTok (t : Tok) : Bool :=
  match t with
  | .msym c => c == 61 || c == 60 || c == 62
  | .cmd c => [w!"le", w!"leq", w!"ge", w!"geq", w!"ne", w!"neq", w!"subseteq", w!"supseteq", w!"in", w!"sim", w!"equiv",
      w!"subsetneq", w!"supsetneq", w!"coloneqq"].contains c || Math.relSyms.contains c
  | _ => false

/-- `\stackrel{(a)}{\le}`, `\overset{\text{def}}{=}`, `\stackrel{d}{=}`: a relation with an
annotation above it. `def`, `\triangle` or `:` above `=` make it `\coloneqq`; `d`, `D`,
`\mathcal{D}`, `\mathcal{L}`, `law` or `dist` above `=` make it equality in distribution. An
annotation that is a label or a reference (`(a)`, `(2.3)`, `\eqref{…}`, `*`) or a reason
in words (`\text{by (2)}`, `\text{IH}`) is dropped. Any other annotation may change what
the relation says (`a.s.`, `n\to\infty`, `!`), and the notation is then not read. -/
def annotatedRel : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    let keep := t :: annotatedRel f ts
    if t.tok != .cmd w!"stackrel" && t.tok != .cmd w!"overset" then keep else
    match ts with
    | a :: r1 =>
      if a.tok != .lbrace then keep else
      match groupBody (r1.length + 1) 0 r1 [] with
      | some (above, b :: r3) =>
        -- (the relation in braces, or alone: `\stackrel{d}=`)
        let relOf : Option (PTok × List PTok) :=
          if b.tok != .lbrace then (if relationTok b.tok then some (b, r3) else none) else
          match groupBody (r3.length + 1) 0 r3 [] with
          | some ([rel], r4) => some (rel, r4)
          | _ => none
        match relOf with
        | some (rel, r4) =>
          if !relationTok rel.tok then keep else
          let letters : Codes := above.flatMap fun u => match u.tok with
            | .mvar c => [c]
            | .word w => w
            | _ => []
          let isDef := letters == w!"def" || letters == w!"Def" ||
            (above.length == 1 && (above.head?.any fun u => u.tok == .cmd w!"triangle" || u.tok == .msym 58))
          -- (the letters alone, in any font: `d`, `\mathrm{d}`, `\mathcal{D}`, `\text{law}`)
          let plain := above.all fun u => match u.tok with
            | .mvar _ | .word _ | .lbrace | .rbrace => true
            | .cmd c => [w!"mathrm", w!"mathcal", w!"mathscr", w!"text", w!"textrm", w!"mathit", w!"operatorname", w!"scriptscriptstyle", w!"scriptstyle"].contains c
            | _ => false
          let isLaw := plain && [w!"d", w!"D", w!"L", w!"law", w!"dist", w!"distr"].contains letters
          let isRef := above.any fun u => match u.tok with
            | .cmd c => [w!"ref", w!"eqref", w!"cref", w!"Cref", w!"cite", w!"ast", w!"star", w!"dagger"].contains c
            | .msym 40 | .msym 41 | .msym 42 | .punct 40 | .punct 41 | .punct 42 => true
            | _ => false
          -- (a reason in words: not the abbreviations that say how the relation holds)
          let isWords := !above.isEmpty && !above.any (fun u => match u.tok with | .mvar _ => true | _ => false) &&
            (above.any fun u => match u.tok with | .word _ => true | _ => false) &&
            ![w!"as", w!"ae", w!"a", w!"p", w!"P", w!"prob", w!"wp", w!"d", w!"D", w!"L", w!"law", w!"dist", w!"distr", w!"def", w!"Def"].contains letters
          if isDef && rel.tok == .msym 61 then ⟨.cmd w!"coloneqq", rel.pos, rel.math⟩ :: annotatedRel f r4
          else if isLaw && rel.tok == .msym 61 then ⟨.cmd w!"leanifyeqd", rel.pos, rel.math⟩ :: annotatedRel f r4
          else if isRef || isWords then rel :: annotatedRel f r4
          else keep
        | none => keep
      | _ => keep
    | [] => keep

/-- `one-to-one` as `injective` (not in `one-to-one correspondence`, a bijection). -/
def oneToOne : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    match Grammar.textWord t, ts with
    | some o1, h1 :: t2 :: h2 :: o2 :: rest =>
      if o1 == w!"one" && h1.tok == .punct 45 && Grammar.textWord t2 == some w!"to" && h2.tok == .punct 45 &&
          Grammar.textWord o2 == some w!"one" && !(rest.head?.any fun u => Grammar.textWord u == some w!"correspondence") then
        ⟨.word w!"injective", t.pos, false⟩ :: oneToOne f rest
      else t :: oneToOne f ts
    | _, _ => t :: oneToOne f ts

/-- `a module over $A$ and over $R$`: `a module over $A$ over $R$`, which the reading of the noun
of types takes as a second type over which the type is a module. -/
def andOver : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    let word (u : PTok) : Option Codes := if u.math then none else match u.tok with | .word w => some (Grammar.lower w) | _ => none
    match ts with
    | o :: m :: rest =>
      if t.tok == .mclose && word o == some w!"and" && word m == some w!"over" then
        t :: ⟨.word w!"over", o.pos, false⟩ :: andOver f rest
      else t :: andOver f ts
    | _ => t :: andOver f ts

/-- `$C$ has pullbacks`: `$C$ is with pullbacks`, where `with pullbacks` is a word of the
vocabulary about a type (a property or structure that the type has). -/
def hasWith (withs : List (List Codes)) : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    let word (u : PTok) : Option Codes := if u.math then none else match u.tok with | .word w => some (Grammar.lower w) | _ => none
    match ts with
    | h :: rest =>
      let ws := rest.map word
      if t.tok == .mclose && (word h == some w!"has" || word h == some w!"have") &&
          withs.any (fun p => !p.isEmpty && ws.take p.length == p.map some) then
        t :: ⟨.word w!"is", h.pos, false⟩ :: ⟨.word w!"with", ((rest.head?.map (·.pos)).getD h.pos), false⟩ :: hasWith withs f rest
      else t :: hasWith withs f ts
    | _ => t :: hasWith withs f ts

/-- `let $(A_i)_{i\in I}$ be a family of subsets of $X$`: `let $A$ be a family of subsets of $X$
indexed by $I$`, which `nounPhrase` reads as a map of the elements of `I` (a family of the
objects of the noun). -/
def familyVars (ts : List PTok) : List PTok :=
  let famSeg : List PTok → Option (PTok × Tok × Tok × List PTok) := fun us =>
    match (us.map (·.tok) : List Tok) with
    | .mopen :: .msym 40 :: a :: .msym 95 :: rest =>
      let (i, r) := match rest with
        | .mvar c :: .msym 41 :: r => (some (Tok.mvar c), r)
        | .lbrace :: .mvar c :: .rbrace :: .msym 41 :: r => (some (Tok.mvar c), r)
        | _ => (none, [])
      match i, r with
      | some i, .msym 95 :: .lbrace :: j :: .cmd c :: ix :: .rbrace :: .mclose :: _ =>
        if j == i && c == w!"in" then
          let n := match rest with | .mvar _ :: _ => 13 | _ => 15
          (us.head?).map fun t0 => (t0, a, ix, us.drop n)
        else none
      | _, _ => none
    | _ => none
  -- (a family of morphisms with their ends, `$(f_i\colon X\to Y_i)_{i\in I}$`: the family, its
  -- index, its source and its target, in which a letter with the index as its subscript is the
  -- family at the index, `Y_i` is `Y(i)`)
  let rec upTo (stop : Tok) : Nat → Nat → List Tok → Option (List Tok × List Tok)
    | 0, _, _ => none
    | _ + 1, _, [] => none
    | f + 1, d, t :: r =>
      if d == 0 && t == stop then some ([], r)
      else
        let d' := if t == .msym 40 || t == .lbrace then d + 1 else if t == .msym 41 || t == .rbrace then d - 1 else d
        (upTo stop f d' r).map fun (a, b) => (t :: a, b)
  let rec atIndex (i : Tok) : Nat → List Tok → List Tok
    | 0, ts => ts
    | _ + 1, [] => []
    | f + 1, .mvar y :: .msym 95 :: .lbrace :: j :: .rbrace :: r =>
      if j == i then [.mvar y, .msym 40, i, .msym 41] ++ atIndex i f r
      else .mvar y :: atIndex i f (.msym 95 :: .lbrace :: j :: .rbrace :: r)
    | f + 1, .mvar y :: .msym 95 :: j :: r =>
      if j == i then [.mvar y, .msym 40, i, .msym 41] ++ atIndex i f r
      else .mvar y :: atIndex i f (.msym 95 :: j :: r)
    | f + 1, t :: r => t :: atIndex i f r
  let famSig : List PTok → Option (PTok × Tok × Tok × Tok × List Tok × List Tok × List PTok) := fun us =>
    match (us.map (·.tok) : List Tok) with
    | .mopen :: .msym 40 :: a :: .msym 95 :: rest =>
      let (i, r, n0) : Option Tok × List Tok × Nat := match rest with
        | .mvar c :: r => (some (Tok.mvar c), r, 5)
        | .lbrace :: .mvar c :: .rbrace :: r => (some (Tok.mvar c), r, 7)
        | _ => (none, [], 0)
      match i, r with
      | some i, c :: r =>
        if c != .cmd w!"colon" && c != .msym 58 then none else
        match upTo (.cmd w!"to") (r.length + 1) 0 r with
        | none => none
        | some (src, r) =>
          match upTo (.msym 41) (r.length + 1) 0 r with
          | some (tgt, .msym 95 :: .lbrace :: j :: .cmd w :: ix :: .rbrace :: .mclose :: _) =>
            if j == i && w == w!"in" && !src.isEmpty && !tgt.isEmpty then
              let n := n0 + 1 + src.length + 1 + tgt.length + 1 + 7
              (us.head?).map fun t0 => (t0, a, i, ix, atIndex i (src.length + 1) src, atIndex i (tgt.length + 1) tgt, us.drop n)
            else none
          | _ => none
      | _, _ => none
    | _ => none
  let word (t : PTok) : Option Codes := if t.math then none else match t.tok with | .word w => some (Grammar.lower w) | _ => none
  let isEnd : List PTok → Bool := fun us => match us with
    | t :: u :: _ => (!t.math && (t.tok == .punct 46 || t.tok == .punct 59)) ||
        ((word t == some w!"and" || (!t.math && t.tok == .punct 44)) && word u == some w!"let")
    | [t] => !t.math && (t.tok == .punct 46 || t.tok == .punct 59)
    | [] => true
  let rec clause : Nat → List PTok → List PTok × List PTok
    | 0, us => ([], us)
    | f + 1, us => if isEnd us then ([], us) else match us with
      | u :: r => let (c, t) := clause f r; (u :: c, t)
      | [] => ([], [])
  -- (after `let`, the family that the clause binds; elsewhere the family, `$(A_i)_{i\in I}$
  -- is pairwise disjoint`, is its letter)
  let rec go : Nat → Bool → List PTok → List PTok
    | 0, _, us => us
    | _ + 1, _, [] => []
    | f + 1, afterLet, t :: rest =>
      -- (`… from $X$ to $Y(i)$ indexed by $i\in I$`, which `nounPhrase` reads as a family of
      -- morphisms)
      if let some (t0, a, i, ix, src, tgt, after) := famSig (t :: rest) then
        let p := t0.pos
        let mt (k : Tok) : PTok := ⟨k, p, true⟩
        let wd (w : Codes) : PTok := ⟨.word w, p, false⟩
        if afterLet then
          let (cl, tail) := clause (after.length + 1) after
          [mt .mopen, mt a, mt .mclose] ++ cl ++ [wd w!"from", mt .mopen] ++ src.map mt ++
            [mt .mclose, wd w!"to", mt .mopen] ++ tgt.map mt ++
            [mt .mclose, wd w!"indexed", wd w!"by", mt .mopen, mt i, mt (.cmd w!"in"), mt ix, mt .mclose] ++
            go f false tail
        else [mt .mopen, mt a, mt .mclose] ++ go f false after
      else
      match famSeg (t :: rest) with
      | some (t0, a, ix, after) =>
        let p := t0.pos
        if afterLet then
          let (cl, tail) := clause (after.length + 1) after
          [⟨.mopen, p, true⟩, ⟨a, p, true⟩, ⟨.mclose, p, true⟩] ++ cl ++
            [⟨.word w!"indexed", p, false⟩, ⟨.word w!"by", p, false⟩, ⟨.mopen, p, true⟩, ⟨ix, p, true⟩, ⟨.mclose, p, true⟩] ++
            go f false tail
        else [⟨.mopen, p, true⟩, ⟨a, p, true⟩, ⟨.mclose, p, true⟩] ++ go f false after
      | none => t :: go f (word t == some w!"let") rest
  go (ts.length + 1) false ts

/-- The number of letters in the formulas between a `let` and a `be`, from the tokens before
`be` (the latest first); `none` if a token that is not a letter, a comma, `and` or `let`
comes first. -/
def letVarCount : Nat → List PTok → Bool → Int → Nat → Option Nat
  | 0, _, _, _, _ => none
  | _ + 1, [], _, _, _ => none
  | f + 1, t :: ts, inMath, depth, n =>
    if inMath then
      match t.tok with
      | .mopen => letVarCount f ts false 0 (n + 1)
      | .rbrace | .msym 41 | .msym 93 => letVarCount f ts true (depth + 1) n
      | .lbrace | .msym 40 | .msym 91 => letVarCount f ts true (depth - 1) n
      | .msym 44 => letVarCount f ts true depth (if depth == 0 then n + 1 else n)
      | .cmd c => if c == w!"in" || c == w!"subseteq" || c == w!"colon" then none else letVarCount f ts true depth n
      | .msym 58 | .msym 61 | .msym 60 | .msym 62 => none
      | _ => letVarCount f ts true depth n
    else if t.tok == .mclose then letVarCount f ts true 0 n
    else if !t.math && t.tok == .punct 44 then letVarCount f ts false 0 n
    else match Grammar.textWord t with
      | some w => if w == w!"let" then (if n > 0 then some n else none)
        else if w == w!"and" then letVarCount f ts false 0 n else none
      | none => none

/-- The number words of `dropCounts`. -/
def countWords : List (Codes × Nat) := [(w!"two", 2), (w!"three", 3), (w!"four", 4), (w!"five", 5), (w!"six", 6)]

/-- `dropCounts`, with the tokens before (the latest first). -/
def dropCountsAux : List PTok → List PTok → List PTok
  | _, [] => []
  | before, t :: ts =>
    let drop : Bool := match Grammar.textWord t >>= (fun w => List.lookup w countWords), before with
      | some n, b :: bs => Grammar.textWord b == some w!"be" && letVarCount (bs.length + 1) bs false 0 0 == some n
      | _, _ => false
    if drop then dropCountsAux (t :: before) ts else t :: dropCountsAux (t :: before) ts

/-- Without the number word of `let $x$, $y$ be two NOUNS` (`$x,y$`, `$x$ and $y$`) where it
counts the variables: they are such objects, as `let $x$, $y$ be NOUNS` (`two` does not
say that they are distinct; `two distinct` does, and keeps its word). -/
def dropCounts (ts : List PTok) : List PTok := dropCountsAux [] ts

/-- Without the parentheticals that constrain nothing: `(possibly infinite)`, `(not
necessarily commutative)`, `(possibly empty)`. -/
def dropUnconstraining : Nat → List PTok → List PTok
  | 0, ts => ts
  | _, [] => []
  | f + 1, t :: ts =>
    if !t.math && t.tok == .punct 40 then
      let inner := ts.takeWhile fun u => !(u.tok == .punct 41)
      let closes := (ts.drop inner.length).head?.any fun u => u.tok == .punct 41 && !u.math
      let words := inner.filterMap fun u => if u.math then none else match u.tok with
        | .word w => some (Grammar.lower w)
        | _ => none
      let plain := inner.all fun u => !u.math && (match u.tok with
        | .word _ | .punct 45 | .punct 44 => true
        | _ => false)
      let lead := words.take 1 == [w!"possibly"] || words.take 2 == [w!"not", w!"necessarily"]
      if closes && plain && lead && words.length ≥ 2 then dropUnconstraining f (ts.drop (inner.length + 1))
      else t :: dropUnconstraining f ts
    else t :: dropUnconstraining f ts

/-- Is there a determiner before (the tokens before, the latest first), with words, hyphens
and commas between? -/
def detBefore : Nat → List PTok → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | f + 1, u :: us =>
    if u.math then false else
    match Grammar.textWord u with
    | some w => if [w!"a", w!"an", w!"every", w!"each", w!"any", w!"some", w!"all", w!"no"].contains w then true else detBefore f us
    | none => if u.tok == .punct 45 || u.tok == .punct 44 then detBefore f us else false

/-- `adjectiveCommas`, with the tokens before (the latest first). -/
def adjCommasAux (firsts lasts : List Codes) : List PTok → List PTok → List PTok
  | _, [] => []
  | before, t :: ts =>
    let drop : Bool := !t.math && t.tok == .punct 44 && (match before, ts with
      | b :: bs, a :: _ => (match Grammar.textWord b, Grammar.textWord a with
          | some wb, some wa => lasts.contains wb && firsts.contains wa && detBefore (bs.length + 1) bs
          | _, _ => false)
      | _, _ => false)
    if drop then adjCommasAux firsts lasts (t :: before) ts else t :: adjCommasAux firsts lasts (t :: before) ts

/-- Without the commas between the adjectives before a noun: `a compact, connected metric
space` as `a compact connected metric space`. A comma goes where it follows a determiner
(`a`, `an`, `every`, `each`, `any`, `some`, `all`, `no`) and words only, the word before it
ends an adjective and the word after it begins one (of the vocabulary, or a notion of the
article). -/
def adjectiveCommas (V : Vocab) (notions : List (List Codes)) (ts : List PTok) : List PTok :=
  let firsts : List Codes := V.adjectives.filterMap (·.words.head?) ++
    V.mods.filterMap (fun m => match m.phrase.head? with | some (.w w) => some w | _ => none) ++ notions.filterMap (·.head?)
  let lasts : List Codes := V.adjectives.filterMap (·.words.getLast?) ++
    V.mods.filterMap (fun m => match m.phrase.getLast? with | some (.w w) => some w | _ => none) ++ notions.filterMap (·.getLast?)
  adjCommasAux firsts lasts [] ts

/-- Words around a formula that say nothing more than the formula: `$φ$ holds` is `$φ$`,
`the inequality $φ$` is `$φ$`; and `If $φ$ then $ψ$` has its comma, `real $x$` its noun,
`there is … $y$ with $φ$` is `such that $φ$`. `there` says whether `there is|exists` came
before in the sentence, `cond` whether the sentence is inside the condition of an `if`:
there `any` is left alone, since `if $f(x)=0$ for any $x$` asks for one `x` only. -/
def standardForms : Nat → Bool → Bool → Option PTok → List PTok → List PTok
  | 0, _, _, _, ts => ts
  | _ + 1, _, _, _, [] => []
  | f + 1, there, cond, prev, t :: ts =>
    let lw (p : PTok) : Option Codes := match p.tok with
      | .word v => if p.math then none else some (Grammar.lower v)
      | _ => none
    let afterMath := match prev with | some p => p.tok == .mclose | none => false
    let beforeMath := match ts with | n :: _ => n.tok == .mopen | [] => false
    let word (v : Codes) : PTok := ⟨.word v, t.pos, false⟩
    let prevWord := prev.bind lw
    let beforeEnd := match ts with
      | n :: _ => (match n.tok with | .punct _ => true | _ => false)
      | [] => true
    let kinds : List Codes := [w!"inequality", w!"identity", w!"equality", w!"estimate", w!"bound", w!"formula", w!"relation"]
    match lw t with
    | some v =>
      -- `$φ$ holds`
      if (v == w!"holds" || v == w!"hold") && afterMath then standardForms f there cond prev ts
      -- `$(a_n)$ converges to $l$`, `$(a_n)$ converges`, `$(a_n)$ diverges`: the modifiers
      -- `converging to`, `convergent`, `divergent`
      else if v == w!"converges" && afterMath && (match ts with
          | n :: m :: _ => lw n == some w!"to" && m.tok == .mopen
          | _ => false) then
        word w!"is" :: word w!"converging" :: standardForms f there cond (some (word w!"converging")) ts
      -- `$B$ spans $V$`, `$S$ generates $G$`: a spanning or generating set of it
      else if (v == w!"spans" || v == w!"generates") && afterMath && beforeMath then
        word w!"is" :: word w!"a" :: word (if v == w!"spans" then w!"spanning" else w!"generating") :: word w!"set" ::
          word w!"of" :: standardForms f there cond (some (word w!"of")) ts
      -- `$G$ has order $n$`, `$g$ has finite order`, `$K$ has characteristic $p$`: the
      -- modifiers `of order $n$`, `of finite order`, `of characteristic $p$`
      else if (v == w!"has" || v == w!"have") && afterMath && (match ts with
          | n :: m :: _ =>
            let quantity (x : Option Codes) : Bool := match x with
              | some x => [w!"order", w!"characteristic", w!"dimension", w!"index", w!"degree"].contains x
              | none => false
            (quantity (lw n) && m.tok == .mopen) ||
              -- (`has dimension at most $3$`)
              (quantity (lw n) && (lw m == some w!"at") && (match ts.drop 2 with
                | q :: k :: _ => (lw q == some w!"most" || lw q == some w!"least") && k.tok == .mopen
                | _ => false)) ||
              (((lw n).map fun x => [w!"finite", w!"infinite", w!"prime", w!"odd", w!"even", w!"positive"].contains x).getD false &&
                quantity (lw m))
          | _ => false) then
        word (if v == w!"has" then w!"is" else w!"are") :: word w!"of" :: standardForms f there cond (some (word w!"of")) ts
      else if (v == w!"converges" || v == w!"diverges") && afterMath && (beforeEnd || (match ts with
          | n :: _ => ((lw n).map fun x => [w!"if", w!"iff", w!"whenever", w!"since", w!"and", w!"or", w!"but"].contains x).getD false
          | [] => false)) then
        word w!"is" :: word (if v == w!"converges" then w!"convergent" else w!"divergent") ::
          standardForms f there cond (some (word w!"convergent")) ts
      -- `the inequality $φ$`
      else if v == w!"the" && (match ts with
          | k :: n :: _ => ((lw k).map kinds.contains).getD false && n.tok == .mopen
          | _ => false) then standardForms f there cond prev (ts.drop 1)
      -- `Then the sequence $(a_n^2)$ converges`, `the number $n^3-n$ is divisible by $6$`: the
      -- formula (not after `of`: `the limit of the sequence $a$` is a notion's)
      else if v == w!"the" && (prevWord == some w!"then" || prevWord == some w!"that" ||
          prevWord == some w!"and" || prevWord == some w!"if" || (prev.map (·.tok == .punct 44)).getD false ||
          (prev.isNone && (match ts with | k :: _ => lw k == some w!"sequence" || lw k == some w!"series" | _ => false))) && (match ts with
          | k :: n :: _ => (lw k == some w!"sequence" || lw k == some w!"series" || lw k == some w!"number" || lw k == some w!"integer") && n.tok == .mopen
          | _ => false) then standardForms f there cond prev (ts.drop 1)
      -- `If $φ$ then $ψ$`
      else if v == w!"then" && afterMath then
        ⟨.punct 44, t.pos, false⟩ :: t :: standardForms f there cond (some t) ts
      -- `we obtain $φ$`
      else if (v == w!"get" || v == w!"obtain" || v == w!"find") && prevWord == some w!"we" && beforeMath then
        word w!"have" :: standardForms f there cond (some t) ts
      -- `Let $X$ follow a normal distribution with …`, `$X$ has a Poisson distribution with
      -- …`: a random variable with it
      else if (v == w!"follow" || v == w!"follows" || v == w!"have" || v == w!"has") && (match ts with
            | a :: d :: _ => (lw a == some w!"a" || lw a == some w!"an" || lw a == some w!"the") &&
                (lw d).any fun x => [w!"normal", w!"standard", w!"poisson", w!"exponential", w!"uniform", w!"bernoulli", w!"binomial"].contains x
            | _ => false) && afterMath then
        let verb := if v == w!"follow" || v == w!"have" then w!"be" else w!"is"
        word verb :: word w!"a" :: word w!"random" :: word w!"variable" :: word w!"with" ::
          standardForms f there cond (some (word w!"with")) ts
      -- `at least two vertices`: the number `$2$`
      else if (prevWord == some w!"least" || prevWord == some w!"most" || prevWord == some w!"exactly") &&
          ([w!"two", w!"three", w!"four", w!"five", w!"six", w!"seven", w!"eight", w!"nine", w!"ten"].idxOf? v).isSome then
        let k := ([w!"two", w!"three", w!"four", w!"five", w!"six", w!"seven", w!"eight", w!"nine", w!"ten"].idxOf v) + 2
        ⟨.mopen, t.pos, false⟩ :: ⟨.mnum k, t.pos, true⟩ :: ⟨.mclose, t.pos, false⟩ :: standardForms f there cond (some ⟨.mclose, t.pos, false⟩) ts
      -- `$\sum a_n$ converges absolutely`: `… is absolutely convergent`
      else if v == w!"converges" && afterMath && (match ts with
          | a :: e :: _ => lw a == some w!"absolutely" && (match e.tok with | .punct _ => true | _ => false)
          | _ => false) then
        word w!"is" :: word w!"absolutely" :: word w!"convergent" :: standardForms f there cond (some t) (ts.drop 1)
      -- `Let $(a,b)$ be a pair of integers`, `a triple of …`, `an ordered pair of …`: `Let
      -- $a,b$ be integers` (letters and commas only between the parentheses)
      else if v == w!"let" && (match ts with
          | o :: l :: _ => o.tok == .mopen && l.tok == .msym 40
          | _ => false) && (
          let inner := (ts.drop 2).takeWhile (·.tok != .mclose)
          let after := ts.drop (inner.length + 3)
          let after := match after with
            | b :: a :: rest => if lw b == some w!"be" && (lw a == some w!"a" || lw a == some w!"an") then rest else []
            | _ => []
          let after := match after with | o :: rest => if lw o == some w!"ordered" then rest else after | [] => []
          inner.getLast?.map (·.tok) == some (.msym 41) && inner.length ≥ 4 &&
          (inner.dropLast.all fun p => match p.tok with | .mvar _ | .msym 44 | .cmd _ => true | _ => false) &&
          (match after with
            | k :: o :: _ => (lw k).any (fun x => [w!"pair", w!"triple", w!"tuple", w!"quadruple"].contains x) && lw o == some w!"of"
            | _ => false)) then
        let inner := (ts.drop 2).takeWhile (·.tok != .mclose)
        let after := ts.drop (inner.length + 3)
        -- (after `be a [ordered] pair of`)
        let rest := (after.dropWhile fun p => lw p != some w!"of").drop 1
        match ts with
        | o :: _ =>
          t :: o :: inner.dropLast ++ [⟨.mclose, t.pos, false⟩, word w!"be"] ++ standardForms f there cond (some (word w!"be")) rest
        | [] => [t]
      -- `either A or B`: `A or B`
      else if v == w!"either" && ts.any (fun p => lw p == some w!"or") then standardForms f there cond prev ts
      -- `NP can be written as a NP'`, `… can be expressed as …`: `NP is a NP'`
      else if v == w!"can" && (match ts with
          | b :: w :: a :: _ => lw b == some w!"be" && (lw w == some w!"written" || lw w == some w!"expressed" || lw w == some w!"represented") && lw a == some w!"as"
          | _ => false) then
        word w!"is" :: standardForms f there cond (some (word w!"is")) (ts.drop 3)
      -- `a Poisson random variable with parameter $\lambda$` (binomial, exponential, normal,
      -- Gaussian, Bernoulli): `a random variable that is Poisson distributed with …`
      else if (match lw t with
          | some d => [w!"poisson", w!"binomial", w!"exponential", w!"normal", w!"gaussian", w!"bernoulli"].contains d
          | none => false) && (match ts with
          | r :: va :: wi :: _ => lw r == some w!"random" && (lw va == some w!"variable" || lw va == some w!"variables") && lw wi == some w!"with"
          | _ => false) then
        match ts with
        | r :: va :: rest =>
          let d := (lw t).getD []
          let adv : Codes := if d == w!"poisson" then w!"Poisson" else if d == w!"binomial" then w!"binomially"
            else if d == w!"exponential" then w!"exponentially" else if d == w!"bernoulli" then w!"Bernoulli" else w!"normally"
          r :: va :: word w!"that" :: word (if lw va == some w!"variables" then w!"are" else w!"is") :: word adv :: word w!"distributed" ::
            standardForms f there cond (some (word w!"distributed")) rest
        | _ => t :: standardForms f there cond (some t) ts
      -- `φ whenever $ψ$`: `φ for $ψ$` (for every value of the new variables of `ψ`, inside the
      -- clause that `φ` is part of: `there is $\delta>0$ such that … whenever $|x|<\delta$`)
      else if v == w!"whenever" && beforeMath then word w!"for" :: standardForms f there cond (some (word w!"for")) ts
      -- `Let $(X,d)$ be a metric space`: the space `X`, whose distance `d` is the vocabulary's
      -- (`(V,\|\cdot\|)`, a normed space, likewise)
      else if (v == w!"let" || v == w!"and") && (match ts with
          | o :: l :: x :: c :: _ => o.tok == .mopen && l.tok == .msym 40 && (match x.tok with | .mvar _ => true | _ => false) && c.tok == .msym 44
          | _ => false) && (
          let inner := (ts.drop 1).takeWhile (·.tok != .mclose)
          let after := ts.drop (inner.length + 2)
          inner.getLast?.map (·.tok) == some (.msym 41) &&
          (after.take 12).any (fun p => lw p == some w!"space" || lw p == some w!"spaces") &&
          ((after.head? >>= lw) == some w!"be" || (after.head? >>= lw) == some w!"and")) then
        match ts with
        | o :: _ :: x :: rest =>
          let inner := rest.takeWhile (·.tok != .mclose)
          t :: o :: x :: standardForms f there cond (some x) (rest.drop inner.length)
        | _ => t :: standardForms f there cond (some t) ts
      -- `non-abelian`, `non-empty`: one word, `nonabelian` (the negation of the adjective,
      -- where the vocabulary does not name the word itself)
      else if (Lex.nonJoin (t :: ts)).isSome then
        match Lex.nonJoin (t :: ts) with
        | some (w, rest) => standardForms f there cond prev (word w :: rest)
        | none => t :: standardForms f there cond (some t) ts
      -- `for all real $x$`
      -- (not before a size and the noun it qualifies, `a real $2\times2$ matrix`, `a real
      -- $n$-vector`)
      else if v == w!"real" && beforeMath && !(match ts.dropWhile (·.tok != .mclose) with
          | _ :: n :: _ => (lw n).any fun x => [w!"matrix", w!"matrices", w!"vector", w!"vectors", w!"polynomial",
              w!"polynomials", w!"function", w!"functions", w!"sequence", w!"sequences", w!"random", w!"symmetric",
              w!"square", w!"diagonal", w!"orthogonal", w!"invertible", w!"array", w!"arrays"].contains x
          | _ => false) then t :: word w!"number" :: standardForms f there cond (some t) ts
      -- `Let $x$ be real.`
      else if v == w!"real" && prevWord == some w!"be" && beforeEnd then
        word w!"a" :: t :: word w!"number" :: standardForms f there cond (some t) ts
      -- `Any real number $x$ satisfies`, `for any $x$`: every one, outside a condition
      -- (not `any two`, which says something of every two of them)
      else if v == w!"any" && !cond && (prev.isNone || prevWord == some w!"for") &&
          !(match ts with | n :: _ => lw n == some w!"two" | [] => false) then
        word w!"every" :: standardForms f there cond (some t) ts
      -- `Given $x>0$, we have`
      else if v == w!"given" && prev.isNone && beforeMath then
        word w!"for" :: standardForms f there cond (some t) ts
      -- `for all $x$ we have $φ$`
      else if v == w!"we" && afterMath && (match ts with | n :: _ => lw n == some w!"have" | [] => false) then
        ⟨.punct 44, t.pos, false⟩ :: t :: standardForms f there cond (some t) ts
      -- `such that for all $x$ we have $φ$`
      else if v == w!"that" && prevWord == some w!"such" &&
          (match ts with | n :: _ => lw n == some w!"for" | [] => false) then
        t :: ⟨.punct 44, t.pos, false⟩ :: standardForms f there cond (some t) ts
      -- `there is a real number $y>0$ with $y<x$`
      else if v == w!"with" && there && afterMath && beforeMath &&
          !(ts.any fun p => lw p == some w!"such") then
        word w!"such" :: word w!"that" :: standardForms f false cond (some t) ts
      else
        -- (after `such that`, a `with` is no longer that of the objects that exist: `… such
        -- that $φ$ for all real numbers $x$ with $ψ$`)
        let there' := (there && v != w!"such") || ((v == w!"is" || v == w!"exists" || v == w!"exist") &&
          (match prev with | some p => lw p == some w!"there" | none => false))
        let cond' := (cond || v == w!"if") && v != w!"then"
        t :: standardForms f there' cond' (some t) ts
    | none =>
      -- `Then $(X,d)$ is complete.`: the space `X` of `Let $(X,d)$ be a metric space` (the letter
      -- of a space and the vocabulary's distance, before `is`)
      let spaceOf : Option PTok := match t.tok, ts with
        | .mopen, l :: x :: c :: d :: r :: e :: n :: _ =>
          if l.tok == .msym 40 && c.tok == .msym 44 && r.tok == .msym 41 && e.tok == .mclose &&
              (lw n == some w!"is" || lw n == some w!"are") &&
              (match x.tok, d.tok with
                | .mvar u, .mvar k => 65 ≤ u && u ≤ 90 && k == 100
                | _, _ => false) then some x else none
        | _, _ => none
      -- `$a^2\equiv0$ or $a^2\equiv1\pmod4$`: the modulus of the second congruence is also that
      -- of the first
      let sharedMod : Option (List PTok) := do
        if t.tok != .mopen then none
        let body1 := ts.takeWhile (·.tok != .mclose)
        let rest1 := ts.drop body1.length
        if !(body1.any (·.tok == .cmd w!"equiv")) || body1.any (fun p => p.tok == .cmd w!"pmod" || p.tok == .cmd w!"bmod") then none
        -- (the first congruence after it with a modulus, through `or` and `and`: `$x\equiv0$ or
        -- $x\equiv1$ or $x\equiv8\pmod9$`)
        let rec ahead : Nat → List PTok → Option (List PTok)
          | 0, _ => none
          | g + 1, rest =>
            match rest with
            | _ :: conj :: open2 :: more =>
              if !(lw conj == some w!"or" || lw conj == some w!"and") || open2.tok != .mopen then none else
              let body2 := more.takeWhile (·.tok != .mclose)
              if !(body2.any (·.tok == .cmd w!"equiv")) then none else
              match body2.findIdx? (·.tok == .cmd w!"pmod") with
              | some k => some (body2.drop k)
              | none => ahead g (more.drop body2.length)
            | _ => none
        let modToks ← ahead 6 rest1
        some (body1 ++ modToks ++ rest1)
      -- `integers $p$ and $q\ne0$`: the condition of the last name, `integers $p$ and $q$ with
      -- $q\ne0$` (not of both, as `$p,q\ne0$` says)
      let lastCond : Option (List PTok) := do
        if t.tok != .mopen then none
        let pw ← prevWord
        if pw.getLast? != some 115 then none
        -- (a verb is no plural noun: `$d$ divides $n$ and $d<n$` is two statements)
        if [w!"divides", w!"equals", w!"exceeds", w!"satisfies", w!"is", w!"has", w!"contains", w!"implies", w!"gives",
            w!"yields", w!"denotes", w!"dominates", w!"bounds", w!"majorizes", w!"minimizes", w!"maximizes", w!"intersects",
            w!"meets", w!"covers", w!"generates", w!"fixes", w!"stabilizes", w!"normalizes", w!"centralizes", w!"induces",
            w!"extends", w!"restricts", w!"lifts", w!"maps", w!"sends", w!"takes", w!"precedes", w!"follows", w!"separates",
            w!"represents", w!"solves", w!"annihilates", w!"preserves", w!"respects", w!"determines", w!"defines"].contains pw then none
        let isRel (p : PTok) (inOk : Bool) : Bool := match p.tok with
          | .cmd c => [w!"ne", w!"neq", w!"ge", w!"geq", w!"le", w!"leq"].contains c ||
              (inOk && [w!"in", w!"notin"].contains c)
          | .msym c => c == 60 || c == 62
          | _ => false
        let a :: _ := ts | none
        let .mvar _ := a.tok | none
        let body1 := ts.takeWhile (·.tok != .mclose)
        let c1 :: andW :: o2 :: more := ts.drop body1.length | none
        if c1.tok != .mclose || lw andW != some w!"and" || o2.tok != .mopen then none
        -- (`integers $m\ge0$ and $n\ge0$`: both names are of the noun, each with its condition,
        -- `integers $m$ and $n$ with $m\ge0$ and $n\ge0$`; not a membership after a condition,
        -- `integers $n\ge1$ and $x\in\mathbb{R}$`, whose set says what `x` is)
        let cond1 : Bool := match body1 with
          | [_] => false
          | _ :: rel :: _ :: _ => isRel rel false
          | _ => true
        if body1.length == 2 || (body1.length > 1 && !cond1) then none
        let body2 := more.takeWhile (·.tok != .mclose)
        let v :: rel :: _ := body2 | none
        let .mvar _ := v.tok | none
        if !isRel rel !cond1 then none
        let close2 :: after := more.drop body2.length | none
        let w (x : Codes) : PTok := ⟨.word x, o2.pos, false⟩
        let condToks := (if cond1 then [t] ++ body1 ++ [c1, w w!"and"] else []) ++ [o2] ++ body2 ++ [close2]
        let tail := match after with
          | n :: rest => if lw n == some w!"with" then condToks ++ [w w!"and"] ++ rest else condToks ++ after
          | [] => condToks
        some ([a, c1, andW, o2, v, close2, w w!"with"] ++ tail)
      match spaceOf, sharedMod, lastCond with
      | some x, _, _ => t :: x :: standardForms f there cond (some x) (ts.drop 5)
      | none, some ts', _ => t :: standardForms f there cond (some t) ts'
      | none, none, some ts' => t :: standardForms f there cond (some t) ts'
      | none, none, none => t :: standardForms f there cond (some t) ts

/-- Other wordings around a formula, as the forms that are read: `a NP $x$ satisfying
$φ$` is `a NP $x$ with $φ$`, and before a display `such that DISPLAY` (also `with
DISPLAY`); `with DISPLAY[,] we have …` (`satisfying`, `one has`) is `with $φ$, we have …`; `The inequality DISPLAY holds [for …]` (`identity`, `equality`, `equation`,
`estimate`, `bound`, `relation`, `formula`) is `We have DISPLAY [for …]`. The first is for a
sentence that begins with `Let` (`inLet`): `Let $u$ be a function satisfying DISPLAY.` -/
def formulaWordings : Nat → Bool → Bool → List PTok → List PTok
  | 0, _, _, ts => ts
  | _ + 1, _, _, [] => []
  | f + 1, start, inLet, t :: ts =>
    let isW (p : PTok) (ws : List Codes) : Bool := !p.math && (match p.tok with
      | .word v => ws.contains (Grammar.lower v)
      | _ => false)
    let display (p : PTok) : Bool := match p.tok with
      | .begin e => Lex.wDisplayEnvs.contains e
      | _ => false
    -- (the formula or display at the start of `r`: its tokens with its delimiters, and the rest)
    let formula (r : List PTok) : Option (List PTok × List PTok) := match r with
      | o :: r1 =>
        if o.tok == .mopen then
          let inner := r1.takeWhile (·.tok != .mclose)
          match r1.drop inner.length with
          | c :: rest => some (o :: inner ++ [c], rest)
          | [] => none
        else match o.tok with
          | .begin e =>
            if !Lex.wDisplayEnvs.contains e then none else
            let inner := r1.takeWhile (·.tok != .finish e)
            match r1.drop inner.length with
            | c :: rest => some (o :: inner ++ [c], rest)
            | [] => none
          | _ => none
      | [] => none
    let kinds : List Codes := [w!"inequality", w!"identity", w!"equality", w!"equation", w!"estimate", w!"bound", w!"relation", w!"formula"]
    let holdsForm : Option (List PTok) := match ts with
      | k :: r =>
        if !(start && isW t [w!"the"] && isW k kinds) then none else
        match formula r with
        | some (fm, h :: rest) =>
          if !isW h [w!"holds", w!"hold"] then none else
          let rest := match rest with
            | x :: r' => if isW x [w!"true"] then r' else rest
            | [] => rest
          some ([⟨.word w!"we", t.pos, false⟩, ⟨.word w!"have", t.pos, false⟩] ++ fm ++ formulaWordings f false inLet rest)
        | _ => none
      | [] => none
    -- `with DISPLAY[,] we have …` (`satisfying`; `one has`): a display between the words of
    -- the sentence is its formula, as `with $φ$, we have …`
    let inlineForm : Option (List PTok) := do
      if !isW t [w!"with", w!"satisfying"] then none
      let n ← ts.head?
      if !display n then none
      let (fm, rest) ← formula ts
      let inner := (fm.drop 1).dropLast
      if inner.isEmpty || inner.any (!·.math) then none
      let inner := match inner.reverse with
        | p :: r => if p.tok == .msym 44 then r.reverse else inner
        | [] => inner
      let rest := match rest with
        | p :: r => if !p.math && p.tok == .punct 44 then r else rest
        | [] => rest
      let w ← rest.head?
      if !isW w [w!"we", w!"one"] then none
      some ({ t with tok := .word w!"with" } :: ⟨.mopen, n.pos, true⟩ :: inner ++
        [⟨.mclose, n.pos, true⟩, ⟨.punct 44, n.pos, false⟩] ++ formulaWordings f false inLet rest)
    match holdsForm <|> inlineForm with
    | some r => r
    | none =>
    match ts with
    | n :: _ =>
      if inLet && isW t [w!"satisfying"] && n.tok == .mopen then { t with tok := .word w!"with" } :: formulaWordings f false inLet ts
      else if inLet && isW t [w!"satisfying", w!"with"] && display n then
        [⟨.word w!"such", t.pos, false⟩, ⟨.word w!"that", t.pos, false⟩] ++ formulaWordings f false inLet ts
      else t :: formulaWordings f (start && isW t [w!"then", w!"moreover", w!"hence", w!"thus", w!"also"] || (start && t.tok == .punct 44))
        (inLet || (start && isW t [w!"let"])) ts
    | [] => [t]

/-- The characters of the tokens of a type that a quotient is of (a letter; what stands in
parentheses, `$(X\times Y)/{\sim}$`; the name of a type that the reading has bound), for
the names of the quotient. -/
def tokCodes (ts : List Tok) : Codes := ts.flatMap fun t => match t with
  | .mvar c => [c]
  | .cmd n => 92 :: n
  | .msym c => [c]
  | _ => [63]

/-- The tokens of a type by its name as a binder has it: a letter, or a name with a
backslash (a type that the reading has bound, such as a product). -/
def tyToks (name : Codes) : Option (List Tok) :=
  match name with
  | [g] => some [.mvar g]
  | 92 :: rest => if rest.isEmpty then none else some [.cmd rest]
  | _ => none

/-- The name of the type that `$G/N$` binds (`type`), and of its map: no letter of an
article, since a command of LaTeX has no `@`. `rel`: of a quotient by an equivalence relation
(`$X/{\sim}$`), whose name ends with `~`. -/
def quotName (type : Bool) (g : List Tok) (n : Nat) (rel : Bool := false) : Codes :=
  (if type then w!"@Q" else w!"@q") ++ tokCodes g ++ [n] ++ (if rel then [126] else [])

/-- The name of the map of a type that `$G/N$` binds (`quotName`), with its backslash. -/
def isQuotMap (name : Codes) : Bool := name.take 3 == w!"\\@q"

/-- The name of the map of a quotient by an equivalence relation. -/
def isRelQuotMap (name : Codes) : Bool := isQuotMap name && name.getLast? == some 126

/-- A relation symbol that is a name (`\sim`, and the symbols of `Math.relSyms`) as a number:
that of its character (`∼` for `\sim`); and back. -/
def symCode (c : Codes) : Option Nat :=
  if c == w!"sim" then some 8764 else Math.relSymTable.lookup c
def symOfCode (n : Nat) : Option Codes :=
  if n == 8764 then some w!"sim" else (Math.relSymTable.find? fun (e : Codes × Nat) => e.2 == n).map (·.1)

/-- What a quotient is taken by, in `quotientPairs`: a letter, or a relation symbol (as the
number of its character, `symCode`). Its name as a binder has it, and its tokens. -/
def byName (n : Nat) : Codes := match symOfCode n with | some c => [92] ++ c | none => [n]
def byToks (n : Nat) : List Tok := match symOfCode n with | some c => [.lbrace, .cmd c, .rbrace] | none => [.mvar n]

/-- The quotients that a sentence writes, `$G/N$` for two letters, `$X/{\sim}$`
(`$X/\sim$`), and with a type in parentheses, `$(X\times Y)/{\sim}$`: each as the tokens of
what is divided and what it is divided by. Not inside a larger term that the quotient would
be a part of in another way (`G/N_1`, `aG/N`, `G/N(x)`, `f(x)/N`). -/
def quotientPairs (ts : List PTok) : List (List Tok × Nat) :=
  let toks := ts.map fun (p : PTok) => p.tok
  let glued (t : Option Tok) : Bool := match t with
    | some (.mvar _) | some (.mnum _) | some .rbrace | some .lbrace => true
    | some (.msym c) => c == 41 || c == 40 || c == 94 || c == 95 || c == 47
    | _ => false
  -- (what stands after the slash at `i`: what the quotient is by, and its number of tokens)
  let by_ (i : Nat) : Option (Nat × Nat) := match toks[i + 1]?, toks[i + 2]?, toks[i + 3]? with
    | some (.mvar n), _, _ => some (n, 1)
    | some (.cmd c), _, _ => (symCode c).map (·, 1)
    | some .lbrace, some (.cmd c), some .rbrace => (symCode c).map (·, 3)
    | _, _, _ => none
  -- (the tokens in parentheses that end before the slash: back to the one that opens them)
  let rec back : List Tok → Nat → List Tok → Option (List Tok × List Tok)
    | [], _, _ => none
    | t :: more, d, acc =>
      if t == .msym 41 then back more (d + 1) (t :: acc)
      else if t == .msym 40 then (if d == 0 then some (acc, more) else back more (d - 1) (t :: acc))
      else back more d (t :: acc)
  ((List.range toks.length).filterMap fun i =>
    if toks[i]? != some (.msym 47) || !(ts[i]?.any fun (p : PTok) => p.math) || i == 0 then none else
    (by_ i).bind fun ((n, k) : Nat × Nat) =>
      if glued toks[i + k + 1]? then none else
      match toks[i - 1]? with
      | some (.mvar g) =>
        if 65 ≤ g && g ≤ 90 && !glued (if i ≥ 2 then toks[i - 2]? else none) then some ([Tok.mvar g], n) else none
      | some (.msym 41) =>
        (back (toks.take (i - 1)).reverse 0 []).bind fun ((inner, more) : List Tok × List Tok) =>
          if inner.isEmpty || glued more.head? then none else some (inner, n)
      | _ => none).eraseDups

/-- `N` is bound as what a quotient is taken by: a part of its condition says so (`quot`:
`Vocab.constQuot`), of a subset in the whole type (a normal subgroup, an ideal) or of a
relation (an equivalence relation). -/
def quotientBy (quot : List Codes) (bs : List BindInfo) (n : Nat) : Bool :=
  let rec parts : Nat → Tm → List Tm
    | f + 1, .and a b => parts f a ++ parts f b
    | _, t => [t]
  bs.any fun b => b.name == byName n && (match b.pred with
    | some (.lam _ _ p) => (parts 64 p).any fun h => match Notation.headBeta 8 h with
      | .app (.app (.constAt i _) (.lam _ .tt .tt)) (.loc 0) => !(quot.getD i []).isEmpty
      | .app (.constAt i _) (.loc 0) => !(quot.getD i []).isEmpty
      | _ => false
    | _ => false)

/-- The equivalence relations among the binders, each with the type that it is on, as
`quotientPairs` has them: of a type with a capital letter, a relation with a letter or the
symbol `\sim` (`tyNames`: the letters of the types). -/
def relationPairs (quot : List Codes) (bs : List BindInfo) (tyNames : List Codes) : List (List Tok × Nat) :=
  (bs.filterMap fun b =>
    let n? : Option Nat := match b.name with
      | [c] => some c
      | 92 :: c => symCode c
      | _ => none
    match n?, b.ty with
    | some n, .fn (.tvar k) (.fn _ .prop) =>
      (match (tyNames[k]?).bind tyToks with
      | some g => if quotientBy quot bs n then some (g, n) else none
      | none => none)
    | _, _ => none).eraseDups

/-- The tokens with the name `rep` in the place of each run of the tokens `pat` in a formula. -/
def replaceToks (pat : List Tok) (rep : Tok) : Nat → List PTok → List PTok
  | 0, ts => ts
  | _, [] => []
  | f + 1, a :: rest =>
    if a.math && !pat.isEmpty && ((a :: rest).take pat.length).map (fun (p : PTok) => p.tok) == pat then
      { a with tok := rep } :: replaceToks pat rep f (rest.drop (pat.length - 1))
    else a :: replaceToks pat rep f rest

/-- The sentence with `$G/N$` as the name of the type that it binds. -/
def quotientNamed (g : List Tok) (n : Nat) (rel : Bool) (ts : List PTok) : List PTok :=
  let name : Tok := .cmd (quotName true g n rel)
  let whats : List (List Tok) := [[Tok.msym 40] ++ g ++ [Tok.msym 41]] ++ (match g with | [_] => [g] | _ => [])
  let bys : List (List Tok) := match symOfCode n with
    | some c => [[Tok.lbrace, Tok.cmd c, Tok.rbrace], [Tok.cmd c]]
    | none => [[Tok.mvar n]]
  (whats.flatMap fun w => bys.map fun b => w ++ [Tok.msym 47] ++ b).foldl
    (fun (acc : List PTok) (pat : List Tok) => replaceToks pat name (acc.length + 1) acc) ts

/-- The sentence that binds what `$G/N$` is. `kind` `0`: a group with a surjective
homomorphism from `G` whose kernel is `N`; `1`: a commutative ring with a surjective ring
homomorphism; `2`, of an equivalence relation: a set with a surjective map from `G` under
which two elements have the same value where they are related. The kernel and the relation
of the map are said with the vocabulary's own names (`\@quot`, `\@relquot`), by which the
translator knows the type as the quotient of Mathlib or of Lean. -/
def quotientBinder (kind : Nat) (g : List Tok) (n pos : Nat) : List PTok :=
  let w (s : Codes) : PTok := ⟨.word s, pos, false⟩
  let m (t : Tok) : PTok := ⟨t, pos, true⟩
  let q := Tok.cmd (quotName true g n (kind ≥ 2))
  let p := Tok.cmd (quotName false g n (kind ≥ 2))
  [w w!"Let", m .mopen, m q, m .mclose, w w!"be", w w!"a"] ++
  (if kind == 1 then [w w!"commutative", w w!"ring"] else if kind == 0 then [w w!"group"] else [w w!"set"]) ++
  [w w!"and", w w!"let", m .mopen, m p, m (.msym 58)] ++ g.map m ++ [m (.cmd w!"to"), m q, m .mclose,
   w w!"be", w w!"a", w w!"surjective"] ++
  (if kind == 1 then [w w!"ring", w w!"homomorphism"] else if kind == 0 then [w w!"homomorphism"] else [w w!"map"]) ++
  [w w!"with", m .mopen, m (.cmd (if kind ≥ 2 then w!"@relquot" else w!"@quot")), m p, m (.msym 61)] ++
  -- (`3`: by a relation that the article defines, with the obligation that it is an
  -- equivalence relation, `\@eqrel`)
  (if kind == 3 then [m (.cmd w!"@eqrel"), m (.msym 40)] ++ (byToks n).map m ++ [m (.msym 41)] else (byToks n).map m) ++
  [m .mclose, ⟨.punct 46, pos, false⟩]

/-- `$[x]$` as the class of `x` in a quotient by a relation: `p(x)` for the map `p` of the
quotient. Not an interval or a pair (`[a,b]`), not an index (`[G:H]`), not after a name
(`K[x]`). -/
def classBrackets (p : Tok) : Nat → Option Tok → List PTok → List PTok
  | 0, _, ts => ts
  | _, _, [] => []
  | f + 1, prev, a :: rest =>
    let glued : Bool := match prev with
      | some (.mvar _) | some (.mnum _) | some .rbrace => true
      | some (.msym c) => c == 41 || c == 93
      | _ => false
    if a.math && a.tok == .msym 91 && !glued then
      let inner := rest.takeWhile fun (t : PTok) =>
        !(t.tok == .msym 93 || t.tok == .msym 91 || t.tok == .msym 44 || t.tok == .msym 58 || t.tok == .mclose)
      match rest.drop inner.length with
      | close :: after =>
        if close.tok == .msym 93 && !inner.isEmpty then
          [{ a with tok := p }, { a with tok := .msym 40 }] ++ inner ++ [{ close with tok := .msym 41 }] ++
            classBrackets p f (some (.msym 41)) after
        else a :: classBrackets p f (some a.tok) rest
      | [] => a :: classBrackets p f (some a.tok) rest
    else a :: classBrackets p f (some a.tok) rest

/-- The formula that the tokens begin with: its tokens, and the tokens after it. -/
def formulaAt (ts : List PTok) : Option (List PTok × List PTok) :=
  match ts with
  | o :: rest =>
    if o.tok != .mopen then none else
    let inner := rest.takeWhile fun (p : PTok) => p.tok != .mclose
    (match rest.drop inner.length with
    | _ :: after => some (inner, after)
    | [] => none)
  | [] => none

/-- `Let $(G,\star)$ be a group.`, `a ring $(R,\oplus,\odot)$`, `a partially ordered set
$(P,\preceq)$`: a structure named with the symbols of its notation. The sentence with the
letter alone (`Let $G$ be a group.`), the letter, and the symbols in their order. -/
def tupleBinder (ts : List PTok) : Option (List PTok × Nat × List Tok) :=
  let toks := ts.map fun (p : PTok) => p.tok
  -- (the symbols after the letter, each after a comma, up to the closing parenthesis: with
  -- the number of tokens read)
  let rec syms : Nat → List Tok → List Tok → Option (List Tok × Nat)
    | 0, _, _ => none
    | f + 1, .msym 44 :: .lbrace :: t :: .rbrace :: rest, acc => (syms f rest (acc ++ [t])).map fun (r, n) => (r, n + 4)
    | f + 1, .msym 44 :: t :: rest, acc => (syms f rest (acc ++ [t])).map fun (r, n) => (r, n + 2)
    | _ + 1, .msym 41 :: .mclose :: _, acc => if acc.isEmpty then none else some (acc, 1)
    | _, _, _ => none
  (List.range toks.length).findSome? fun i =>
    match toks.drop i with
    | .mopen :: .msym 40 :: .mvar x :: rest =>
      (syms (rest.length + 1) rest []).bind fun (ss, n) =>
        let symbol (t : Tok) : Bool := match t with
          | .cmd _ => true
          | .msym c => c == 43 || c == 42
          | _ => false
        if !ss.all symbol then none else
        match ts[i + 2]? with
        | some px => some (ts.take (i + 1) ++ [px] ++ ts.drop (i + 3 + n), x, ss)
        | none => none
    | _ => none

/-- `For $x\in X$ let $\bar{x}=e$.` (`\tilde x`, `\overline{x}`, …; `set`, `define`, `put`): a
decoration over the variable of the sentence, defined as a map. The sentence with the
decoration applied to the variable, `$\bar(x)=e$`, which defines the symbol. -/
def decorDef (ts : List PTok) : Option (List PTok) := do
  let isW (p : PTok) (w : Codes) : Bool := !p.math && p.tok == .word w
  let fo :: rest := ts | none
  if !(isW fo w!"For" || isW fo w!"for") then none
  let rest := if rest.head?.any (fun p => isW p w!"all" || isW p w!"every" || isW p w!"each") then rest.drop 1 else rest
  let (binder, rest) ← formulaAt rest
  let vars := (binder.takeWhile fun (p : PTok) => p.tok != .cmd w!"in").filterMap fun (p : PTok) =>
    match p.tok with | .mvar c => some c | _ => none
  -- (the words up to the formula of the definition, and its first tokens)
  let pre := rest.takeWhile fun (p : PTok) => p.tok != .mopen
  if !(pre.any fun p => isW p w!"let" || isW p w!"set" || isW p w!"define" || isW p w!"put" || isW p w!"write") then none
  let body := rest.drop pre.length
  let o :: f := body | none
  let (d, v, after) ← match f with
    | ⟨.cmd d, _, _⟩ :: ⟨.lbrace, _, _⟩ :: ⟨.mvar v, _, _⟩ :: ⟨.rbrace, _, _⟩ :: after => some (d, v, after)
    | ⟨.cmd d, _, _⟩ :: ⟨.mvar v, _, _⟩ :: after => some (d, v, after)
    | _ => none
  if !Math.decorations.contains d || !vars.contains v then none
  let eqs := match after.head? with
    | some p => p.tok == .msym 61 || p.tok == .cmd w!"coloneqq"
    | none => false
  if !eqs then none
  let m (t : Tok) : PTok := ⟨t, o.pos, true⟩
  some (ts.take (ts.length - body.length) ++ [o, m (.cmd d), m (.msym 40), m (.mvar v), m (.msym 41)] ++ after)

/-- `For every map $g\colon X\to\mathbb{R}$ and every $x\in X$ let $(Tg)(x)=e$.` (`set`,
`define`, `put`, `write`; `\coloneqq`): an operator written before the object it is applied to.
The sentence with the object as the first argument, `$T(g,x)=e$`, which defines the operator;
`$(Tg)(x)$` is then its value, as a map beside an object of its domain is. The operator and
the object are one letter or Greek letter each, and the arguments letters between commas. -/
def operatorDef (ts : List PTok) : Option (List PTok) := do
  let isW (p : PTok) (w : Codes) : Bool := !p.math && p.tok == .word w
  let fo :: _ := ts | none
  if !(isW fo w!"For" || isW fo w!"for") then none
  let k ← ts.findIdx? fun p => isW p w!"let" || isW p w!"set" || isW p w!"define" || isW p w!"put" || isW p w!"write"
  let post := ts.drop k
  let j ← post.findIdx? fun (p : PTok) => p.tok == .mopen
  let isName (p : PTok) : Bool := match p.tok with
    | .mvar _ => true
    | .cmd n => Math.greekNames.contains n
    | _ => false
  let o1 :: t :: g :: c1 :: o2 :: rest := post.drop (j + 1) | none
  if !(o1.tok == .msym 40 && isName t && isName g && c1.tok == .msym 41 && o2.tok == .msym 40) then none
  let args := rest.takeWhile fun (p : PTok) => p.tok != .msym 41
  let after := rest.drop (args.length + 1)
  let letters := args.filter fun (p : PTok) => p.tok != .msym 44
  if letters.isEmpty || args.length != 2 * letters.length - 1 || !(letters.all isName) then none
  if !(after.head?.any fun (p : PTok) => p.tok == .msym 61 || p.tok == .cmd w!"coloneqq") then none
  let m (tk : Tok) : PTok := ⟨tk, t.pos, true⟩
  some (ts.take (k + j + 1) ++ [t, m (.msym 40), g, m (.msym 44)] ++ args ++ [m (.msym 41)] ++ after)

/-- `Define a binary operation $\star$ on $X$ by $x\star y=e$.` (`an operation`; `by
$m(x,y)=e$` for a letter; with `for all $x,y\in X$` after it or not): the operation as an
object of the article, a definition of the symbol. The sentence that says the same in a form
that is read: `For $x,y\in X$ let $x\star y=e$.` -/
def operationDef (ts : List PTok) : Option (List PTok) := do
  let isW (p : PTok) (w : Codes) : Bool := !p.math && p.tok == .word w
  let ts := if ts.head?.any (fun p => isW p w!"We") then ts.drop 1 else ts
  let d :: a :: rest := ts | none
  if !((isW d w!"Define" || isW d w!"define") && (isW a w!"a" || isW a w!"an")) then none
  let rest := if rest.head?.any (fun p => isW p w!"binary") then rest.drop 1 else rest
  let o :: rest := rest | none
  if !isW o w!"operation" then none
  let (name, rest) ← formulaAt rest
  let on :: rest := rest | none
  if !isW on w!"on" then none
  let (carrier, rest) ← formulaAt rest
  let by_ :: rest := rest | none
  if !isW by_ w!"by" then none
  let (f, rest) ← formulaAt rest
  -- the letters of the two elements
  let (x, y) ← match (f.take 6).map (fun (p : PTok) => p.tok), name.map (fun (p : PTok) => p.tok) with
    | .mvar x :: .cmd s :: .mvar y :: .msym 61 :: _, [.cmd s'] => if s == s' && x != y then some (x, y) else none
    | [.mvar r, .msym 40, .mvar x, .msym 44, .mvar y, .msym 41], [.mvar r'] => if r == r' && x != y then some (x, y) else none
    | _, _ => none
  -- (`for all $x,y\in X$` after it says the same again)
  let rest := match rest with
    | fo :: more =>
      if !isW fo w!"for" then rest else
      let more := if more.head?.any (fun p => isW p w!"all" || isW p w!"every") then more.drop 1 else more
      (match formulaAt more with
      | some (_, after) => after
      | none => rest)
    | [] => rest
  if !(rest.all fun (p : PTok) => !p.math && p.tok == .punct 46) then none
  let pos := d.pos
  let w (s : Codes) : PTok := ⟨.word s, pos, false⟩
  let m (t : Tok) : PTok := ⟨t, pos, true⟩
  some ([w w!"For", m .mopen, m (.mvar x), m (.msym 44), m (.mvar y), m (.cmd w!"in")] ++ carrier ++ [m .mclose, w w!"let", m .mopen] ++ f ++
    [m .mclose, ⟨.punct 46, pos, false⟩])

/-- `Define a relation $\sim$ on $X$ by $x\sim y$ if and only if $φ$.` (`a relation $R$ …
by $R(x,y)$ if $φ$`): the relation as an object of the article, a definition of the symbol.
The sentence that says the same in a form that is read: `For $x\in X$ let
${\sim}(x)=\{y\in X:φ\}$.` (the elements related to `x`). -/
def relationDef (ts : List PTok) : Option (List PTok) := do
  let isW (p : PTok) (w : Codes) : Bool := !p.math && p.tok == .word w
  let ts := if ts.head?.any (fun p => isW p w!"We") then ts.drop 1 else ts
  let d :: a :: r :: rest := ts | none
  if !((isW d w!"Define" || isW d w!"define") && isW a w!"a" && isW r w!"relation") then none
  let (name, rest) ← formulaAt rest
  let on :: rest := rest | none
  if !isW on w!"on" then none
  let (carrier, rest) ← formulaAt rest
  let by_ :: rest := rest | none
  if !isW by_ w!"by" then none
  let (lhs, rest) ← formulaAt rest
  -- the letters of the two elements
  let (x, y) ← match lhs.map (fun (p : PTok) => p.tok), name.map (fun (p : PTok) => p.tok) with
    | [.mvar x, .cmd s, .mvar y], [.cmd s'] => if s == s' && (symCode s).isSome then some (x, y) else none
    | [.mvar r, .msym 40, .mvar x, .msym 44, .mvar y, .msym 41], [.mvar r'] => if r == r' then some (x, y) else none
    | _, _ => none
  -- `if`, `if and only if`, `whenever`
  let rest ← match rest with
    | i :: a :: o :: i2 :: more =>
      if isW i w!"if" && isW a w!"and" && isW o w!"only" && isW i2 w!"if" then some more
      else if isW i w!"if" || isW i w!"whenever" then some (a :: o :: i2 :: more) else none
    | i :: more => if isW i w!"if" || isW i w!"whenever" then some more else none
    | [] => none
  -- the condition: one formula, and the period
  let (cond, rest) ← formulaAt rest
  if !(rest.all fun (p : PTok) => !p.math && p.tok == .punct 46) then none
  let pos := d.pos
  let w (s : Codes) : PTok := ⟨.word s, pos, false⟩
  let m (t : Tok) : PTok := ⟨t, pos, true⟩
  let nameToks : List PTok := match name.map (fun (p : PTok) => p.tok) with
    | [Tok.cmd c] => [m .lbrace, m (.cmd c), m .rbrace]
    | _ => name
  some ([w w!"For", m .mopen, m (.mvar x), m (.cmd w!"in")] ++ carrier ++ [m .mclose, w w!"let", m .mopen] ++ nameToks ++
    [m (.msym 40), m (.mvar x), m (.msym 41), m (.msym 61), m (.csym 123), m (.mvar y), m (.cmd w!"in")] ++ carrier ++
    [m (.msym 58)] ++ cond ++ [m (.csym 125), m .mclose, ⟨.punct 46, pos, false⟩])

/-- `Define $g\colon A\to B$ by $φ$ …`: a map that the article defines by a property (its
values on the classes of a quotient, `$g([x])=f(x)$`). The name of the map, and the
sentence that binds a map with that property: `Let $g\colon A\to B$ be a map with $φ$ …`.
The sentence also claims that there is such a map: `There is a map $g\colon A\to B$ with
$φ$ …` (`compileOneCore`). The name, that claim and the binder. -/
def defineBy (ts : List PTok) : Option (Codes × List PTok × List PTok) := do
  let isW (p : PTok) (w : Codes) : Bool := !p.math && p.tok == .word w
  let ts := if ts.head?.any (fun p => isW p w!"We") then ts.drop 1 else ts
  let d :: rest := ts | none
  if !(isW d w!"Define" || isW d w!"define") then none
  let (sig, rest) ← formulaAt rest
  if !(sig.any (fun (p : PTok) => p.tok == .msym 58 || p.tok == .cmd w!"colon") &&
      sig.any (fun (p : PTok) => p.tok == .cmd w!"to" || p.tok == .cmd w!"rightarrow")) then none
  let by_ :: rest := rest | none
  if !isW by_ w!"by" then none
  let name : Codes ← match sig.map (fun (p : PTok) => p.tok) with
    | .mvar g :: _ => some [g]
    | .cmd n :: .lbrace :: .mvar g :: .rbrace :: _ => if Math.decorations.contains n then some (92 :: n ++ [123, g, 125]) else none
    | .cmd n :: .mvar g :: _ => if Math.decorations.contains n then some (92 :: n ++ [123, g, 125]) else none
    | _ => none
  let pos := d.pos
  let w (s : Codes) : PTok := ⟨.word s, pos, false⟩
  let f : List PTok := [⟨.mopen, pos, true⟩] ++ sig ++ [⟨.mclose, pos, true⟩]
  some (name, [w w!"There", w w!"is", w w!"a", w w!"map"] ++ f ++ [w w!"with"] ++ rest,
    [w w!"Let"] ++ f ++ [w w!"be", w w!"a", w w!"map", w w!"with"] ++ rest)

/-- The name of the type that is the domain of the set `a` (`domainBinder`): no letter of
an article. -/
def domainName (a : Codes) : Codes := w!"@S" ++ a

/-- The key under which the table of the results (`envTable`) has a set that a result uses as
a domain: no label of an article (a label has no character `0`). -/
def domainKey (a : Codes) : Codes := 0 :: a

/-- The name at the head of the tokens of a formula, as a binder has it, with the number of
its tokens: a letter, a Greek letter, a letter in a font (`\mathcal{A}`). -/
def nameAt : List PTok → Option (Codes × Nat)
  | ⟨.mvar g, _, _⟩ :: _ => some ([g], 1)
  | ⟨.cmd n, _, _⟩ :: ⟨.lbrace, _, _⟩ :: ⟨.mvar c, _, _⟩ :: ⟨.rbrace, _, _⟩ :: _ =>
    if [w!"mathcal", w!"mathscr", w!"mathfrak", w!"mathbf", w!"mathsf"].contains n then some (92 :: n ++ [123, c, 125], 4) else none
  | ⟨.cmd n, _, _⟩ :: _ => if Math.greekNames.contains n then some (92 :: n, 1) else none
  | _ => none

/-- The tokens of such a name. -/
def nameToks (a : Codes) : List Tok :=
  match a with
  | [g] => [.mvar g]
  | 92 :: rest =>
    (match rest.reverse with
    | 125 :: c :: 123 :: font => [.cmd font.reverse, .lbrace, .mvar c, .rbrace]
    | _ => [.cmd rest])
  | _ => []

/-- The names that stand where a signature has a type: `$f\colon A\to Y$`, `$g\colon
Y\to A$`, `$\mu\colon\mathcal{A}\to X$`. -/
def domainLetters (ts : List PTok) : List Codes :=
  let rec go (prev : Option Tok) : List PTok → List Codes
    | [] => []
    | a :: rest =>
      let colon (t : Option Tok) : Bool := t == some (.msym 58) || t == some (.cmd w!"colon")
      let arrow (t : Option Tok) : Bool := t == some (.cmd w!"to") || t == some (.cmd w!"rightarrow")
      let hit : Option Codes := if !a.math then none else (nameAt (a :: rest)).bind fun ((nm, k) : Codes × Nat) =>
        let next := (rest.drop (k - 1)).head?.map (·.tok)
        if (colon prev && arrow next) || (arrow prev && next == some .mclose) then some nm else none
      hit.toList ++ go (some a.tok) rest
  (go none ts).eraseDups

/-- The sentence with the set `g` as its domain, where a signature has it as a type (`skip`:
the tokens of a name that is being replaced). -/
def domainNamed (g : Codes) : Nat → Option Tok → List PTok → List PTok
  | _, _, [] => []
  | skip + 1, prev, _ :: rest => domainNamed g skip prev rest
  | 0, prev, a :: rest =>
    let colon (t : Option Tok) : Bool := t == some (.msym 58) || t == some (.cmd w!"colon")
    let arrow (t : Option Tok) : Bool := t == some (.cmd w!"to") || t == some (.cmd w!"rightarrow")
    let here : Option Nat := if !a.math then none else (nameAt (a :: rest)).bind fun ((nm, k) : Codes × Nat) =>
      let next := (rest.drop (k - 1)).head?.map (·.tok)
      if nm == g && ((colon prev && arrow next) || (arrow prev && next == some .mclose)) then some k else none
    match here with
    | some k => { a with tok := .cmd (domainName g) } :: domainNamed g (k - 1) (some (.cmd (domainName g))) rest
    | none => a :: domainNamed g 0 (some a.tok) rest

/-- A `Let` sentence whose last `let` binds a map with a set in a type position (`Let $A$ be a
subset of $X$ and let $f\colon A\to Y$ be a map.`): what stands before that `let`, as a
sentence, and the rest as another `Let` sentence. -/
def splitLetBeforeMap (ts : List PTok) : Option (List PTok × List PTok) :=
  let isW (p : PTok) (w : Codes) : Bool := !p.math && p.tok == .word w
  if !(ts.head?.any fun p => isW p w!"Let") then none else
  -- the formula of the signature: the first one with a colon and an arrow
  let sig : Option Nat := (List.range ts.length).find? fun i => (ts[i]?.any fun (p : PTok) => p.tok == .mopen) &&
    (let seg := (ts.drop (i + 1)).takeWhile fun (p : PTok) => p.tok != .mclose
     seg.any (fun (p : PTok) => p.tok == .msym 58 || p.tok == .cmd w!"colon") &&
     seg.any (fun (p : PTok) => p.tok == .cmd w!"to" || p.tok == .cmd w!"rightarrow") &&
     !(domainLetters (ts.drop i)).isEmpty)
  sig.bind fun m =>
    -- the `let` before it, after the first word
    let lets := (List.range m).filter fun i => i > 0 && (ts[i]?.any fun (p : PTok) => isW p w!"let")
    lets.getLast?.bind fun i =>
      -- (without the `and` and the comma before the `let`)
      let before := ((ts.take i).reverse.dropWhile fun (p : PTok) => isW p w!"and" || (!p.math && p.tok == .punct 44)).reverse
      let pos := ((ts[i]?).map fun (p : PTok) => p.pos).getD 0
      if before.length < 2 then none else
      some (before ++ [⟨.punct 46, pos, false⟩], (⟨.word w!"Let", pos, false⟩ : PTok) :: ts.drop (i + 1))

/-- A `Let` sentence with further `let`s (`Let $A$ be a subset of $X$, let $a\in A$ and let
$f\colon A\to A$ be a map.`): its parts, each as a `Let` sentence of its own, which say the
same one after the other. None where the sentence is not of this form. -/
def splitLets (ts : List PTok) : List (List PTok) :=
  let isW (p : PTok) (w : Codes) : Bool := !p.math && p.tok == .word w
  if !(ts.head?.any fun p => isW p w!"Let") then [] else
  let body := if ts.getLast?.any (fun (p : PTok) => !p.math && p.tok == .punct 46) then ts.dropLast else ts
  let rec go (cur : List PTok) (acc : List (List PTok)) : List PTok → List (List PTok)
    | [] => (cur.reverse :: acc).reverse
    | p :: rest =>
      if isW p w!"let" then go [⟨.word w!"Let", p.pos, false⟩] (cur.reverse :: acc) rest else go (p :: cur) acc rest
  -- (each part without the `and` and the comma before the next `let`, with its period)
  let clean (part : List PTok) : List PTok :=
    let b := (part.reverse.dropWhile fun (p : PTok) => isW p w!"and" || (!p.math && p.tok == .punct 44)).reverse
    b ++ [⟨.punct 46, (b.getLast?.map fun (p : PTok) => p.pos).getD 0, false⟩]
  let parts := (go [] [] body).map clean
  if parts.length < 2 || parts.any (·.length < 4) then [] else parts

/-- The sentence that binds the domain of the set `g`: a type with its inclusion into the
type of the objects of `g`, whose values are the elements of `g` (the words are the
vocabulary's own, `@domain` and `@set`). -/
def domainBinder (g : Codes) (pos : Nat) : List PTok :=
  let w (s : Codes) : PTok := ⟨.word s, pos, false⟩
  let m (t : Tok) : PTok := ⟨t, pos, true⟩
  [w w!"Let", m .mopen, m (.cmd (domainName g)), m .mclose, w w!"be", w w!"a", w w!"@domain",
   w w!"of", w w!"@set", m .mopen] ++ (nameToks g).map m ++ [m .mclose, ⟨.punct 46, pos, false⟩]

/-- `a(n) $n\times n$ matrix over $R$`: a square matrix over `R` indexed by a finite type with
`n` elements, which the result binds (`\@I…` with the tokens of `n` in its name). The
sentence with `a square matrix over $R$ indexed by $\@I…$` in its place, the tokens of `n`,
and the name; none where the sentence has no such phrase. -/
def matrixSize (ts : List PTok) : Option (List PTok × List Tok × Codes) := do
  let i ← (List.range ts.length).find? fun i => match ts[i]?, ts[i + 1]? with
    | some a, some b => !a.math && (a.tok == .word w!"a" || a.tok == .word w!"an") && b.tok == .mopen
    | _, _ => false
  let rest := ts.drop (i + 2)
  let j ← rest.findIdx? (·.tok == .mclose)
  let inner := (rest.take j).map (·.tok)
  let k ← inner.findIdx? (· == .cmd w!"times")
  let n := inner.take k
  if n.isEmpty || inner.drop (k + 1) != n then none
  let after := rest.drop (j + 1)
  match (after.take 2).map (·.tok) with
  | [Tok.word mw, Tok.word ow] => if mw != w!"matrix" || ow != w!"over" then none
  | _ => none
  let after2 := after.drop 2
  if (after2.head?.map (·.tok)) != some .mopen then none
  let e ← after2.findIdx? (·.tok == .mclose)
  let pos := (ts[i]?.map (·.pos)).getD 0
  let w (c : Codes) : PTok := ⟨.word c, pos, false⟩
  let m (t : Tok) : PTok := ⟨t, pos, true⟩
  let name : Codes := w!"@I" ++ tokCodes n
  some (ts.take i ++ [w w!"a", w w!"square", w w!"matrix", w w!"over"] ++ after2.take (e + 1) ++
    [w w!"indexed", w w!"by", m .mopen, m (.cmd name), m .mclose] ++ after2.drop (e + 1), n, name)

/-- `matrixSize` at every such phrase of the sentence: the sentence, and the sizes with
the names of their index types, in order (none where there is no such phrase). -/
def matrixSizes : Nat → List PTok → List (List Tok × Codes) → Option (List PTok × List (List Tok × Codes))
  | 0, ts, acc => if acc.isEmpty then none else some (ts, acc)
  | f + 1, ts, acc => match matrixSize ts with
    | some (ts', n, name) => matrixSizes f ts' (acc ++ [(n, name)])
    | none => if acc.isEmpty then none else some (ts, acc)

/-- `a(n) $X\times Y$ matrix over $R$` in general: a matrix with rows indexed by one type and
columns by another is a family of maps from the columns into `R` indexed by the rows (Mathlib
`Matrix I J R` is `I → J → R`), which the reader binds as `a family of maps from $J$ to $R$
indexed by $I$`. A side that is a type of the article (`isType`) is the index set itself;
another side is a size, whose index set is the finite index set with that many elements that
the result binds (`matrixSize`: `\@I…`). With equal sides over a type of the article the
matrix is the square matrix of `matrixSize`; over `\mathbb{R}` it is a family as well. The
sentence with the first such phrase written so, and the sizes with the names of their index
types; none where the sentence has no such phrase. -/
def matrixRect (isType : Codes → Bool) (ts : List PTok) : Option (List PTok × List (List Tok × Codes)) :=
  let at_ (i : Nat) : Option (List PTok × List (List Tok × Codes)) := do
    let a ← ts[i]?
    let b ← ts[i + 1]?
    if a.math || !(a.tok == .word w!"a" || a.tok == .word w!"an") || b.tok != .mopen then none
    let rest := ts.drop (i + 2)
    let j ← rest.findIdx? (·.tok == .mclose)
    let inner := (rest.take j).map (·.tok)
    let k ← inner.findIdx? (· == .cmd w!"times")
    let x := inner.take k
    let y := inner.drop (k + 1)
    if x.isEmpty || y.isEmpty || y.contains (.cmd w!"times") then none
    let after := rest.drop (j + 1)
    match (after.take 2).map (·.tok) with
    | [Tok.word mw, Tok.word ow] => if mw != w!"matrix" || ow != w!"over" then none
    | _ => none
    let after2 := after.drop 2
    if (after2.head?.map (·.tok)) != some .mopen then none
    let e ← after2.findIdx? (·.tok == .mclose)
    let ring := after2.take (e + 1)
    let ringIsType : Bool := match (ring.map (·.tok) : List Tok) with
      | [Tok.mopen, Tok.mvar c, Tok.mclose] => isType [c]
      | _ => false
    let pos := a.pos
    let w (c : Codes) : PTok := ⟨.word c, pos, false⟩
    let m (t : Tok) : PTok := ⟨t, pos, true⟩
    -- (a side: the type itself, or the index set of that size)
    let side (n : List Tok) : Tok × List (List Tok × Codes) :=
      let sized : Tok × List (List Tok × Codes) := (.cmd (w!"@I" ++ tokCodes n), [(n, w!"@I" ++ tokCodes n)])
      match n with
      | [.mvar c] => if isType [c] then (.mvar c, []) else sized
      | _ => sized
    let (ix, sx) := side x
    let (iy, sy) := side y
    if x == y && ringIsType then
      some (ts.take i ++ [w w!"a", w w!"square", w w!"matrix", w w!"over"] ++ ring ++
        [w w!"indexed", w w!"by", m .mopen, m ix, m .mclose] ++ after2.drop (e + 1), sx)
    else
      some (ts.take i ++ [w w!"a", w w!"family", w w!"of", w w!"maps", w w!"from", m .mopen, m iy, m .mclose, w w!"to"] ++ ring ++
        [w w!"indexed", w w!"by", m .mopen, m ix, m .mclose] ++ after2.drop (e + 1), (sx ++ sy).eraseDups)
  (List.range ts.length).findSome? at_

/-- `matrixRect` at every such phrase of the sentence: the sentence, and the sizes with the
names of their index types, in order (none where there is no such phrase). -/
def matrixRects (isType : Codes → Bool) : Nat → List PTok → List (List Tok × Codes) → Bool → Option (List PTok × List (List Tok × Codes))
  | 0, ts, acc, any => if any then some (ts, acc) else none
  | f + 1, ts, acc, any => match matrixRect isType ts with
    | some (ts', sizes) => matrixRects isType f ts' (acc ++ sizes) true
    | none => if any then some (ts, acc) else none

/-- The sentence that binds the index type of `matrixSize`: a finite index set with `n`
elements. -/
def matrixIndexBinder (n : List Tok) (name : Codes) (pos : Nat) : List PTok :=
  let w (c : Codes) : PTok := ⟨.word c, pos, false⟩
  let m (t : Tok) : PTok := ⟨t, pos, true⟩
  [w w!"Let", m .mopen, m (.cmd name), m .mclose, w w!"be", w w!"a", w w!"finite", w w!"index", w w!"set",
   w w!"with", m .mopen] ++ n.map m ++ [m .mclose, w w!"elements", ⟨.punct 46, pos, false⟩]

/-- `Let $V$ be a vector space.`, `For every finite-dimensional vector space $V$, …`: a
noun of types over another type that names none, in a `Let` or in the binder that opens the
sentence, is over a type of its own (`… vector space over a field`, `Noun.argDefault`).
That type is bound with the space, for every such type, so the statement is about every
field: the strongest reading of the sentence, which implies it for the field that the
author has in mind. It is not read so where the sentence would then say less: in an
existence, in a hypothesis, or after the binder. `nouns`: the words of each such noun with
the words of the other. The sentence is read so only where it names the noun once. -/
def overDefault (nouns : List (List Codes × List Codes)) (ts : List PTok) : Option (List PTok) :=
  let wordOf (p : PTok) : Option Codes := if p.math then none else match p.tok with
    | .word v => some (Grammar.lower v)
    | _ => none
  let ws := ts.map wordOf
  let opens : Bool := match ws with
    | some a :: some b :: _ => a == w!"let" || [w!"every", w!"each", w!"any"].contains a ||
        (a == w!"for" && [w!"every", w!"each", w!"any", w!"all"].contains b)
    | some a :: _ => a == w!"let"
    | _ => false
  if !opens then none else
  let isLet := ws.head? == some (some w!"let")
  nouns.findSome? fun (noun, other) =>
    if noun.isEmpty || other.isEmpty then none else
    let at_ (i : Nat) : Bool := (ws.drop i).take noun.length == noun.map some
    let hits := (List.range ts.length).filter at_
    match hits with
    | [i] =>
      -- (in the binder: before the first comma of a sentence that is no `Let`)
      let comma := (ts.findIdx? fun p => !p.math && p.tok == .punct 44).getD ts.length
      if !isLet && i > comma then none else
      -- (`a $K$-vector space`, `a real vector space`: the other type is named)
      let before := if i == 0 then none else ts[i - 1]?
      if before.any (fun p => p.tok == .punct 45 || (wordOf p).any [w!"real", w!"complex", w!"rational"].contains) then none else
      let j := i + noun.length
      -- (after the letter of the noun: `every vector space $V$ over a field`)
      let j := if (ts[j]?).any (·.tok == .mopen) then
          j + ((ts.drop j).findIdx? (·.tok == .mclose)).getD 0 + 1
        else j
      if (ws[j]?).join == some w!"over" then none else
      let pos := ((ts[j - 1]?).map (·.pos)).getD 0
      let an : Codes := if (other.head?.bind (·.head?)).any [97, 101, 105, 111, 117].contains then w!"an" else w!"a"
      some (ts.take j ++ ([w!"over", an] ++ other).map (fun w => (⟨.word w, pos, false⟩ : PTok)) ++ ts.drop j)
    | _ => none

/-- `Assume $a,b\in A$ and $φ$.` where the letters are new: `Let $a,b\in A$ and assume
$φ$.`; `Suppose $a,b\in A$ satisfy $φ$.`: `Let $a,b\in A$ such that $φ$.` It is tried where
the sentence has no reading as a hypothesis about letters that are bound. -/
def assumeAsLet (ts : List PTok) : Option (List PTok) :=
  let isW (p : PTok) (ws : List Codes) : Bool := !p.math && (match p.tok with
    | .word v => ws.contains (Grammar.lower v)
    | _ => false)
  match ts with
  | a :: rest =>
    if !isW a [w!"assume", w!"suppose"] then none else
    let rest := match rest with
      | b :: r => if isW b [w!"that"] then r else rest
      | [] => rest
    (match rest with
    | o :: r1 =>
      if o.tok != .mopen then none else
      let inner := r1.takeWhile (·.tok != .mclose)
      let names := inner.takeWhile (·.tok != .cmd w!"in")
      let isName (p : PTok) : Bool := match p.tok with
        | .mvar _ | .lbrace | .rbrace | .mnum _ => true
        | .msym k => k == 95 || k == 44 || k == 39
        | .cmd k => Math.greekNames.contains k
        | _ => false
      if names.isEmpty || names.length == inner.length || !names.all isName then none else
      (match r1.drop inner.length with
      | c :: n :: tail =>
        -- `Suppose $a,b\in G$ satisfy $φ$.`: `Let $a,b\in G$ such that $φ$.`
        if isW n [w!"satisfy", w!"satisfies"] && (tail.head?.any fun p => p.tok == .mopen) then
          some ([⟨.word w!"Let", a.pos, false⟩, o] ++ inner ++ [c, ⟨.word w!"such", n.pos, false⟩, ⟨.word w!"that", n.pos, false⟩] ++ tail)
        else
        if !isW n [w!"and"] then none else
        let tail := match tail with
          | b :: r => if isW b [w!"that"] then r else tail
          | [] => tail
        if tail.isEmpty then none else
        some ([⟨.word w!"Let", a.pos, false⟩, o] ++ inner ++ [c, n, ⟨.word w!"assume", n.pos, false⟩] ++ tail)
      | _ => none)
    | [] => none)
  | [] => none

/-- Other wordings of a statement, as the forms that are read:

* `Assume $φ$, then …` (`Suppose [that] …, then …`, one sentence) is `If $φ$, then …`;
* `for any $x$ and any $y$` is `for any $x$ and every $y$`;
* `such that for every $x$, we have $φ$` is `such that for every $x$, $φ$`;
* `… and fix $B$` is `… and let $B$`; `… and write $c=e$` is `… and set $c=e$`;
* `are positive numbers and satisfy $φ$` is `are positive numbers with $φ$`;
* `a positive constant $C$` is `a constant $C>0$` (`nonnegative`: `$C\ge0$`);
* `and, moreover, $ψ$` (`furthermore`, `also`, `additionally`) is `and $ψ$`, and `as well`
  before a comma or the end adds nothing;
* `The following estimates hold [for …]: DISPLAY` (`inequalities`, `identities`, `bounds`,
  `equalities`, `relations`, each also in the singular) is `[For …,] we have DISPLAY`, and
  `We have DISPLAY for every $x\in A$.` is `For every $x\in A$, we have DISPLAY.`; `The
  following holds: DISPLAY` and `The following is true: $φ$` likewise;
* `(1) For any …`: the number of a part before its sentence is dropped;
* `Let $x>0$ be given.` (`be arbitrary`) is `Let $x>0$.`; `Let $x,y\in A$ be such that $φ$`
  (`satisfy $φ$`) is `Let $x,y\in A$ such that $φ$`, after each binder with its set;
* `[Then] $x$ satisfies DISPLAY` of letters is `[Then] DISPLAY`;
* `If $x$ is positive, then so is $y$.` is `If $x$ is positive, then $y$ is positive.`;
* `If $φ$, $ψ$[ and $χ$], then …` is `If $φ$ and $ψ$ [and $χ$], then …`; `$φ$ and $ψ$ imply
  $χ$` is `If $φ$ and $ψ$, then $χ$`;
* `such that[,] if $φ$ [and $χ$], then $ψ$` is `such that $φ$ implies $ψ$`;
* `with equality if and only if $φ$ or $ψ$` has one formula `$φ\lor ψ$` (`and`: `\land`);
* `for all $x$, $y\in A$ …` is `for all $x,y\in A$ …`, and `for all integers $m$, $n$ we have`
  is `for all integers $m,n$ we have`, where the sentence goes on with words that say
  nothing of the second formula, and that formula names no letter of the first;
* `Then the following holds: there is …` is `Then there is …`;
* `a constant $C>0$[,] depending only on $d$ [and $e$][,]` (`which|that depends only on`) is
  `a constant $C=C(d,e)>0$`, whose dependence is checked against the order of the binders. -/
def statementWordings (ts0 : List PTok) : List PTok :=
  let isW (p : PTok) (ws : List Codes) : Bool := !p.math && (match p.tok with
    | .word v => ws.contains (Grammar.lower v)
    | _ => false)
  let word (w : Codes) (pos : Nat) : PTok := ⟨.word w, pos, false⟩
  let quants : List Codes := [w!"every", w!"all", w!"any", w!"each"]
  -- (the display at the start of `r`, with its delimiters, and the rest)
  let displayAt (r : List PTok) : Option (List PTok × List PTok) := match r with
    | o :: r1 => (match o.tok with
      | .begin e =>
        if !Lex.wDisplayEnvs.contains e then none else
        let inner := r1.takeWhile (·.tok != .finish e)
        (match r1.drop inner.length with
        | c :: rest => some (o :: inner ++ [c], rest)
        | [] => none)
      | _ => none)
    | [] => none
  -- (the formula at the start of `r`: what is between its dollars, and the rest)
  let mathAt (r : List PTok) : Option (List PTok × List PTok) := match r with
    | o :: r1 =>
      if o.tok != .mopen then none else
      let inner := r1.takeWhile (·.tok != .mclose)
      (match r1.drop inner.length with
      | _ :: rest => some (inner, rest)
      | [] => none)
    | [] => none
  let dollars (inner : List PTok) (pos : Nat) : List PTok := [⟨.mopen, pos, true⟩] ++ inner ++ [⟨.mclose, pos, true⟩]
  -- (the letters of a binder, with their indices and commas, and nothing else)
  let isName (p : PTok) : Bool := match p.tok with
    | .mvar _ | .lbrace | .rbrace | .mnum _ => true
    | .msym k => k == 95 || k == 44 || k == 39
    | .cmd k => Math.greekNames.contains k
    | _ => false
  -- `Assume $φ$, then …`
  let hasThen : Bool := (ts0.zip (ts0.drop 1)).any fun (a, b) => !a.math && a.tok == .punct 44 && isW b [w!"then"]
  let ts1 : List PTok := match ts0 with
    | a :: rest =>
      if isW a [w!"assume", w!"suppose"] && hasThen then
        let rest := match rest with
          | b :: r => if isW b [w!"that"] then r else rest
          | [] => rest
        word w!"If" a.pos :: rest
      else ts0
    | [] => ts0
  -- `The following estimates hold [for …]: DISPLAY`, `We have DISPLAY for every …`
  let kinds : List Codes := [w!"estimates", w!"estimate", w!"inequalities", w!"inequality", w!"identities", w!"identity",
    w!"bounds", w!"bound", w!"equalities", w!"equality", w!"relations", w!"relation"]
  let endPunct (r : List PTok) : List PTok × List PTok :=
    match r.reverse with
    | d :: before => if !d.math && d.tok == .punct 46 then (before.reverse, [d]) else (r, [])
    | [] => ([], [])
  let following : Option (List PTok) := do
    let i ← (List.range ts1.length).find? fun i => match ts1[i]?, ts1[i + 1]?, ts1[i + 2]?, ts1[i + 3]? with
      | some a, some b, some c, some d => isW a [w!"the"] && isW b [w!"following"] &&
          ((isW c kinds && isW d [w!"hold", w!"holds"]) || isW c [w!"hold", w!"holds"] || (isW c [w!"is"] && isW d [w!"true"]))
      | _, _, _, _ => false
    let pre := ts1.take i
    let after := ts1.drop (if (ts1[i + 2]?.any fun c => isW c [w!"hold", w!"holds"]) then i + 3 else i + 4)
    let j ← after.findIdx? fun p => !p.math && p.tok == .punct 58
    let cond := after.take j
    -- (`Then the following holds: there is …`: the words after the colon are the claim)
    let asWords : Bool := (after.drop (j + 1)).head?.any fun p => !p.math && (match p.tok with | .word _ => true | _ => false)
    if asWords && cond.isEmpty then some (pre ++ after.drop (j + 1)) else
    let (disp, rest) ← displayAt (after.drop (j + 1)) <|>
      ((mathAt (after.drop (j + 1))).map fun (inner, rest) => (dollars inner ((after[j]?.map (·.pos)).getD 0), rest))
    let pos := (ts1[i]?.map (·.pos)).getD 0
    -- (the condition after `hold`, `for any $x\ge1$`, comes before `we have`)
    let lead : List PTok := if cond.isEmpty then pre else
      (pre.reverse.dropWhile fun p => p.tok == .punct 44).reverse ++ (if pre.isEmpty then [] else [⟨.punct 44, pos, false⟩]) ++
        cond ++ [⟨.punct 44, pos, false⟩]
    some (lead ++ [word w!"we" pos, word w!"have" pos] ++ disp ++ rest)
  let ts2 := following.getD ts1
  let trailing : Option (List PTok) := match ts2 with
    | a :: b :: r =>
      if !(isW a [w!"we"] && isW b [w!"have"]) then none else
      match displayAt r with
      | some (disp, rest) =>
        let (cond, dot) := endPunct rest
        (match cond with
        | f :: q :: _ =>
          if isW f [w!"for"] && isW q quants && cond.all (fun p => p.math || p.tok == .mopen || p.tok == .mclose || (match p.tok with
              | .word _ => true
              | .punct c => c == 44
              | _ => false)) then
            some (cond ++ [⟨.punct 44, a.pos, false⟩, a, b] ++ disp ++ dot)
          else none
        | _ => none)
      | none => none
    | _ => none
  let ts3 := trailing.getD ts2
  -- `(1) For any …`: the number of a part of a result, before its sentence
  let ts3 : List PTok := match ts3 with
    | o :: l :: c :: rest =>
      if !o.math && o.tok == .punct 40 && !c.math && c.tok == .punct 41 && !rest.isEmpty && (match l.tok with
          | .word w => w.length ≤ 3 && (w.all (fun ch => 48 ≤ ch && ch ≤ 57) || w.all (fun ch => [105, 118, 120].contains ch) || w.length == 1)
          | _ => false) then rest else ts3
    | _ => ts3
  -- `Let $x>0$ be given.` (`be arbitrary`): `Let $x>0$.`
  let ts3 : List PTok := match ts3 with
    | l :: rest =>
      if !isW l [w!"let"] then ts3 else
      (match mathAt rest with
      | some (inner, b :: g :: tail) =>
        if isW b [w!"be"] && isW g [w!"given", w!"arbitrary"] && (tail.head?.all fun p => !p.math && (p.tok == .punct 46 || p.tok == .punct 44)) then
          l :: dollars inner l.pos ++ tail
        else ts3
      | _ => ts3)
    | [] => ts3
  -- `Let $x,y\in A$ be such that $φ$.` (`satisfy`, `satisfying`): `Let $x,y\in A$ such that
  -- $φ$.`, after each binder with its set in a sentence that begins with `Let`
  let rec letSuch : Nat → List PTok → List PTok
    | 0, ts => ts
    | _ + 1, [] => []
    | f + 1, t :: ts =>
      if t.tok != .mopen then t :: letSuch f ts else
      match mathAt (t :: ts) with
      | some (inner, tail) =>
        let names := inner.takeWhile (·.tok != .cmd w!"in")
        if names.isEmpty || names.length == inner.length || !names.all isName then t :: letSuch f ts else
        let such (pos : Nat) : List PTok := [word w!"such" pos, word w!"that" pos]
        (match tail with
        | b :: s1 :: t1 :: tail' =>
          if isW b [w!"be"] && isW s1 [w!"such"] && isW t1 [w!"that"] then dollars inner t.pos ++ such b.pos ++ letSuch f tail'
          else if isW b [w!"satisfy", w!"satisfying"] && s1.tok == .mopen then dollars inner t.pos ++ such b.pos ++ letSuch f (s1 :: t1 :: tail')
          else t :: letSuch f ts
        | _ => t :: letSuch f ts)
      | none => t :: letSuch f ts
  let ts3 : List PTok := match ts3 with
    | l :: _ => if isW l [w!"let"] then letSuch (ts3.length + 1) ts3 else ts3
    | [] => ts3
  -- `[Then] $x$ satisfies $φ$.`: `[Then] $φ$.`
  let ts3 : List PTok :=
    let (lead, body) : List PTok × List PTok := match ts3 with
      | t :: c :: rest => if isW t [w!"then"] then (if !c.math && c.tok == Tok.punct 44 then ([t], rest) else ([t], c :: rest)) else ([], ts3)
      | _ => ([], ts3)
    match mathAt body with
    | some (x, v :: tail) =>
      if !x.isEmpty && x.all isName && isW v [w!"satisfies", w!"satisfy"] && ((mathAt tail).isSome || (displayAt tail).isSome) then lead ++ tail
      else ts3
    | _ => ts3
  -- `If $x$ is positive, then so is $y$.`: `If $x$ is positive, then $y$ is positive.`
  let ts3 : List PTok := match ts3 with
    | i :: rest =>
      if !isW i [w!"if"] then ts3 else
      -- (the subject: `$x$`, or `$x$ and $y$`)
      let subject : Option (List PTok × List PTok) := match mathAt rest with
        | some (x, n :: r1) =>
          if isW n [w!"and"] then
            (match mathAt r1 with
            | some (y, r2) => some (dollars x i.pos ++ [n] ++ dollars y n.pos, r2)
            | none => none)
          else some (dollars x i.pos, n :: r1)
        | _ => none
      (match subject with
      | some (x, v :: r1) =>
        if !isW v [w!"is", w!"are"] then ts3 else
        let adj := r1.takeWhile fun p => !p.math && (match p.tok with | .word _ => true | Tok.punct 45 => true | _ => false)
        (match r1.drop adj.length with
        | c :: th :: so :: v2 :: r2 =>
          if !adj.isEmpty && !c.math && c.tok == Tok.punct 44 && isW th [w!"then"] && isW so [w!"so"] && isW v2 [w!"is", w!"are"] then
            (match mathAt r2 with
            | some (y, tail) =>
              if tail.all (fun p => !p.math && p.tok == Tok.punct 46) then
                [i] ++ x ++ [v] ++ adj ++ [c, th] ++ dollars y so.pos ++ [v2] ++ adj ++ tail
              else ts3
            | none => ts3)
          else ts3
        | _ => ts3)
      | _ => ts3)
    | [] => ts3
  -- `If $φ$, $ψ$, then …`: `If $φ$ and $ψ$, then …`
  let ts3 : List PTok := match ts3 with
    | i :: rest =>
      if !isW i [w!"if"] then ts3 else
      let rec conds : Nat → List PTok → List PTok → Option (List PTok × List PTok)
        | 0, _, _ => none
        | f + 1, r, acc =>
          match mathAt r with
          | some (inner, c :: r1) =>
            let acc := acc ++ dollars inner i.pos
            if !c.math && c.tok == .punct 44 then
              if (r1.head?.any fun p => isW p [w!"then"]) then some (acc, c :: r1)
              else if (r1.head?.any fun p => p.tok == .mopen) then conds f r1 (acc ++ [word w!"and" c.pos])
              else (match r1 with
                | n :: r2 => if isW n [w!"and"] && (r2.head?.any fun p => p.tok == .mopen) then conds f r2 (acc ++ [n]) else none
                | [] => none)
            else if isW c [w!"and"] && (r1.head?.any fun p => p.tok == .mopen) then conds f r1 (acc ++ [c])
            else none
          | _ => none
      (match conds 8 rest [] with
      | some (cs, tail) => if cs.any (fun p => isW p [w!"and"]) then i :: cs ++ tail else ts3
      | none => ts3)
    | [] => ts3
  -- `[Then] $φ$ and $ψ$ imply $χ$.`: `If $φ$ and $ψ$, then $χ$.`
  let ts3 : List PTok :=
    let (lead, body) : List PTok × List PTok := match ts3 with
      | t :: rest => if isW t [w!"then"] then ([t], rest) else ([], ts3)
      | [] => ([], ts3)
    let rec prem : Nat → List PTok → List PTok → Option (List PTok × List PTok)
      | 0, _, _ => none
      | f + 1, r, acc =>
        match mathAt r with
        | some (inner, c :: r1) =>
          let acc := acc ++ dollars inner c.pos
          if isW c [w!"imply"] then some (acc, r1)
          else if isW c [w!"and"] then prem f r1 (acc ++ [c])
          else none
        | _ => none
    match prem 8 body [] with
    | some (ps, concl) =>
      (match mathAt concl with
      | some (_, _) =>
        let pos := (body.head?.map (·.pos)).getD 0
        if ps.any (fun p => isW p [w!"and"]) && !concl.any (fun p => isW p [w!"imply", w!"implies"]) then
          (if lead.isEmpty then [] else lead ++ [⟨.punct 44, pos, false⟩]) ++ [word w!"if" pos] ++ ps ++
            [⟨.punct 44, pos, false⟩, word w!"then" pos] ++ concl
        else ts3
      | none => ts3)
    | none => ts3
  -- `a constant $C>0$[,] depending only on $d$ [and $e$][,]`: `a constant $C=C(d,e)>0$`, the
  -- form whose dependence is checked against the order of the binders
  let rec deps : Nat → List PTok → List (List PTok) → Option (List (List PTok) × List PTok)
    | 0, _, _ => none
    | f + 1, r, acc =>
      match mathAt r with
      | some (d, r1) =>
        if d.isEmpty || !d.all isName then none else
        let acc := acc ++ [d]
        (match r1 with
        | a :: r2 =>
          if isW a [w!"and"] && (r2.head?.any fun p => p.tok == .mopen) then deps f r2 acc
          else if !a.math && a.tok == Tok.punct 44 then
            (match r2 with
            | b :: r3 =>
              if b.tok == .mopen then (match deps f r2 acc with | some x => some x | none => some (acc, r1))
              else if isW b [w!"and"] && (r3.head?.any fun p => p.tok == .mopen) then deps f r3 acc
              else some (acc, r1)
            | [] => some (acc, r1))
          else some (acc, r1)
        | [] => some (acc, r1))
      | none => none
  let rec dependence : Nat → List PTok → List PTok
    | 0, ts => ts
    | _ + 1, [] => []
    | f + 1, t :: ts =>
      if t.tok != .mopen then t :: dependence f ts else
      match mathAt (t :: ts) with
      | some (inner, rest) =>
        let (comma, rest1) : Bool × List PTok := match rest with
          | c :: r => if !c.math && c.tok == Tok.punct 44 then (true, r) else (false, rest)
          | [] => (false, rest)
        -- (`depending on $p$`, `that depends on $p$`, without `only`: the same)
        let after : Option (List PTok) := match rest1 with
          | a :: b :: c :: d :: r =>
            if isW a [w!"depending"] && isW b [w!"only"] && isW c [w!"on"] then some (d :: r)
            else if isW a [w!"depending"] && isW b [w!"on"] then some (c :: d :: r)
            else if isW a [w!"which", w!"that"] && isW b [w!"depends"] && isW c [w!"only"] && isW d [w!"on"] then some r
            else if isW a [w!"which", w!"that"] && isW b [w!"depends"] && isW c [w!"on"] then some (d :: r)
            else none
          | _ => none
        let name := inner.takeWhile fun p => isName p && p.tok != Tok.msym 44
        let relRest := inner.drop name.length
        (match after >>= fun r => deps 8 r [] with
        | some (ds, r2) =>
          if name.isEmpty || (relRest.head?.any fun p => p.tok == Tok.msym 61) || ds.isEmpty then t :: dependence f ts else
          let r2 : List PTok := match r2 with
            | c :: r => if comma && !c.math && c.tok == Tok.punct 44 then r else r2
            | [] => r2
          let m (k : Tok) : PTok := ⟨k, t.pos, true⟩
          let args : List PTok := (ds.intersperse [m (Tok.msym 44)]).flatten
          dollars (name ++ [m (Tok.msym 61)] ++ name ++ [m (Tok.msym 40)] ++ args ++ [m (Tok.msym 41)] ++ relRest) t.pos ++ dependence f r2
        | none => t :: dependence f ts)
      | none => t :: dependence f ts
  -- the words inside the sentence
  let rec go : Nat → Bool → List PTok → List PTok
    | 0, _, ts => ts
    | _ + 1, _, [] => []
    | f + 1, such, t :: ts =>
      match ts with
      | n :: r =>
        -- `such that[,] if $φ$, then $ψ$`: `such that $φ$ implies $ψ$`
        let suchIf : Option (List PTok) :=
          if !(isW t [w!"such"] && isW n [w!"that"]) then none else
          let r1 : List PTok := match r with
            | c :: r' => if !c.math && c.tok == Tok.punct 44 then r' else r
            | [] => r
          match r1 with
          | i :: r2 =>
            if !isW i [w!"if"] then none else
            (match mathAt r2 with
            | some (a, r3) =>
              -- (`if $φ$ and $ψ$`: one formula)
              let (a, r3) : List PTok × List PTok := match r3 with
                | n :: r' =>
                  if !isW n [w!"and"] then (a, r3) else
                  (match mathAt r' with
                  | some (a2, r'') => (a ++ [⟨Tok.cmd w!"land", n.pos, true⟩] ++ a2, r'')
                  | none => (a, r3))
                | [] => (a, r3)
              let r3 : List PTok := match r3 with
                | c :: r' => if !c.math && c.tok == Tok.punct 44 then r' else r3
                | [] => r3
              (match r3 with
              | th :: r4 =>
                if !isW th [w!"then"] then none else
                (match mathAt r4 with
                | some (b, tail) => some ([t, n] ++ dollars a i.pos ++ [word w!"implies" th.pos] ++ dollars b th.pos ++ tail)
                | none => none)
              | [] => none)
            | none => none)
          | [] => none
        -- `with equality if and only if $φ$ or $ψ$`: one formula
        let eqIff : Option (List PTok) :=
          if !isW t [w!"equality"] then none else
          match ts with
          | a :: b :: c :: d :: r1 =>
            if !(isW a [w!"if"] && isW b [w!"and"] && isW c [w!"only"] && isW d [w!"if"]) then none else
            (match mathAt r1 with
            | some (x, j :: r2) =>
              if !isW j [w!"or", w!"and"] then none else
              (match mathAt r2 with
              | some (y, tail) =>
                if !(tail.all fun p => !p.math && p.tok == .punct 46) then none else
                let op : PTok := ⟨.cmd (if isW j [w!"or"] then w!"lor" else w!"land"), j.pos, true⟩
                some ([t, a, b, c, d] ++ dollars (x ++ [op] ++ y) j.pos ++ tail)
              | none => none)
            | _ => none)
          | _ => none
        -- `for all $x$, $y\in A$`: `for all $x,y\in A$`
        let joined : Option (List PTok) :=
          if !isW t (quants ++ [w!"let"]) then none else
          -- (a noun between the quantifier and its letters: `for all integers $m$, $n$`)
          let noun := ts.takeWhile fun p => !p.math && (match p.tok with | .word _ => true | Tok.punct 45 => true | _ => false)
          if noun.length > 4 then none else
          match mathAt (ts.drop noun.length) with
          | some (x, c :: r1) =>
            let names := !x.isEmpty && x.all isName
            if !names || c.math || c.tok != .punct 44 then none else
            (match mathAt r1 with
            | some (y, tail) =>
              -- (the second formula names its letters, before `\in` if it has one, none of
              -- them with a letter of the first; and the sentence goes on with words that
              -- say nothing of `$y$`: at its end, or before a verb, `$y\in A$` or `$y$` could
              -- be what is said of every `$x$`)
              let ys := y.takeWhile (·.tok != .cmd w!"in")
              let letters (l : List PTok) : List Tok := (l.filter fun p => match p.tok with | .mvar _ | .cmd _ => true | _ => false).map (·.tok)
              let hasSet := ys.length < y.length
              let goesOn : Bool := match tail with
                | p :: _ => (isW t [w!"let"] && (hasSet || isW p [w!"be"])) ||
                    (hasSet && !p.math && p.tok == Tok.punct 44) || (!isW t [w!"let"] && isW p [w!"we", w!"there", w!"one"])
                | [] => isW t [w!"let"] && hasSet
              if !ys.isEmpty && ys.all isName && !(letters ys).any (letters x).contains && goesOn then
                some (t :: noun ++ dollars (x ++ [⟨.msym 44, c.pos, true⟩] ++ y) c.pos ++ tail)
              else none
            | none => none)
          | _ => none
        if let some out := suchIf then (out.take 2) ++ go f such (out.drop 2)
        else if let some out := eqIff then out
        else if let some out := joined then (out.take 1) ++ go f such (out.drop 1)
        -- `… as well`: words that add nothing
        else
        if isW t [w!"as"] && isW n [w!"well"] && (match r.head? with
            | some p => !p.math && (p.tok == .punct 46 || p.tok == .punct 44)
            | none => true) then go f such r
        -- `and, moreover, $ψ$` (`furthermore`, `also`, `additionally`): `and $ψ$`
        else if isW t [w!"and"] && (isW n [w!"moreover", w!"furthermore", w!"also", w!"additionally"] ||
            (!n.math && n.tok == .punct 44 && (r.head?.any fun p => isW p [w!"moreover", w!"furthermore", w!"also", w!"additionally"]))) then
          let r1 := if isW n [w!"moreover", w!"furthermore", w!"also", w!"additionally"] then r else r.drop 1
          let r1 := match r1 with
            | c :: r2 => if !c.math && c.tok == .punct 44 then r2 else r1
            | [] => r1
          t :: go f such r1
        -- `and any $y$`
        else if isW t [w!"and"] && isW n [w!"any"] then t :: word w!"every" n.pos :: go f such r
        -- `and fix $B$`
        else if isW t [w!"and"] && isW n [w!"fix"] then t :: word w!"let" n.pos :: go f such r
        -- `and write $c=e$` (not `write $A\subset B$ if …`, `write $N$ for …`)
        else if isW t [w!"and"] && isW n [w!"write"] && (match r with
            | o :: r1 =>
              o.tok == .mopen &&
              (let inner := r1.takeWhile (·.tok != .mclose)
               inner.any (fun p => p.tok == .msym 61 || p.tok == .cmd w!"coloneqq") &&
               !((r1.drop (inner.length + 1)).head?.any fun p => isW p [w!"for", w!"if", w!"when", w!"whenever", w!"to"]))
            | [] => false) then t :: word w!"set" n.pos :: go f such r
        -- `and satisfy $φ$`
        else if isW t [w!"and"] && isW n [w!"satisfy", w!"satisfies"] && (r.head?.any fun p => p.tok == .mopen) then
          word w!"with" t.pos :: go f such r
        -- `a positive constant $C$`
        else if isW t [w!"positive", w!"nonnegative"] && isW n [w!"constant"] && (r.head?.any fun p => p.tok == .mopen) then
          let inner := (r.drop 1).takeWhile (·.tok != .mclose)
          let plain := !inner.isEmpty && inner.all fun p => match p.tok with
            | .mvar _ | .mnum _ | .lbrace | .rbrace => true
            | .msym c => c == 95 || c == 39
            | .cmd c => Math.greekNames.contains c
            | _ => false
          if !plain then t :: go f such ts else
          let rel : List PTok := if isW t [w!"positive"] then [⟨.msym 62, n.pos, true⟩] else [⟨.cmd w!"ge", n.pos, true⟩]
          n :: (r.take 1) ++ inner ++ rel ++ [⟨.mnum 0, n.pos, true⟩] ++ go f such (r.drop (inner.length + 1))
        -- `such that for every $x$ …, we have`
        else if isW t [w!"such"] && isW n [w!"that"] && (match r with
            | a :: b :: _ => isW a [w!"for"] && isW b quants
            | _ => false) then t :: n :: go f true r
        -- (`such that, for every …`)
        else if isW t [w!"such"] && isW n [w!"that"] && (match r with
            | c :: a :: b :: _ => !c.math && c.tok == Tok.punct 44 && isW a [w!"for"] && isW b quants
            | _ => false) then t :: n :: go f true (r.drop 1)
        else if such && isW t [w!"we"] && isW n [w!"have"] then ⟨.punct 44, t.pos, false⟩ :: go f false r
        else if such && !t.math && t.tok == .punct 44 && isW n [w!"we"] && (r.head?.any fun p => isW p [w!"have"]) then
          t :: go f false (r.drop 1)
        else t :: go f (such && !(t.tok == .punct 46 && !t.math)) ts
      | [] => [t]
  let out := go (ts3.length + 1) false ts3
  dependence (out.length + 1) out

/-- `$x$ satisfies $φ$`: `$φ$` (the variables are bound); `$a,b\in R$ satisfy $φ$`:
`$a,b\in R$ and $φ$`. -/
def satisfiesForm : Nat → List PTok → List PTok
  | 0, ts => ts
  | f + 1, ts =>
    match ts.findIdx? (fun t => !t.math && match t.tok with
        | .word v => v == w!"satisfies" || v == w!"satisfy"
        | _ => false) with
    | none => ts
    | some k =>
      let before := ts.take k
      let after := ts.drop (k + 1)
      let opens := match after.head? with | some t => t.tok == .mopen | none => false
      let closes := match before.getLast? with | some t => t.tok == .mclose | none => false
      if !opens || !closes then before ++ [ts[k]!] ++ satisfiesForm f after else
      -- (the formula before: from its `$`)
      let j := ((List.range (k - 1)).reverse.find? fun i => (ts[i]?.map (·.tok)) == some .mopen).getD 0
      let inner := (ts.take (k - 1)).drop (j + 1)
      let bare := inner.all fun t => match t.tok with
        | .mvar _ | .mnum _ => true
        | .csym c => c == 44 || c == 95
        | .msym c => c == 44 || c == 95
        | _ => false
      let pos := ts[k]!.pos
      -- (after a word that opens a clause; not `the function $u$ satisfies`)
      let opener := j == 0 || match ts[j - 1]? with
        | some t => !t.math && match t.tok with
          | .word w => [w!"if", w!"then", w!"that", w!"and", w!"when", w!"whenever", w!"suppose", w!"assume", w!"if"].contains (Grammar.lower w)
          | .punct _ => true
          | _ => false
        | none => true
      if !opener then before ++ [ts[k]!] ++ satisfiesForm f after else
      if bare then ts.take j ++ satisfiesForm f after
      else before ++ [⟨.word w!"and", pos, false⟩] ++ satisfiesForm f after

/-- `(a_n)_{n\ge1}`, `(a_n)_{n=1}^{\infty}`, `(a_n)_{n\in\mathbb{N}}`: a sequence written by its
term, with the range of its index, is the sequence `(a_n)` (its terms are those at the
natural numbers; the range says no more about the sequence). -/
def seqRanges : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    -- Only a range for this very index may disappear. In particular a finite
    -- upper bound must survive, even when the lower endpoint looks familiar.
    let rangeEnd (i : PTok) (r : List PTok) : Option (List PTok) := do
      let .mvar n := i.tok | none
      let ⟨.lbrace, _, _⟩ :: ⟨.mvar k, _, _⟩ :: tail := r | none
      if n != k then none else
      let rest ← match tail with
        | ⟨.cmd op, _, _⟩ :: ⟨.mnum c, _, _⟩ :: ⟨.rbrace, _, _⟩ :: xs =>
          if [w!"ge", w!"geq"].contains op && c ≤ 1 then some xs else none
        | ⟨.cmd op, _, _⟩ :: ⟨.cmd bb, _, _⟩ :: ⟨.lbrace, _, _⟩ :: ⟨.mvar 78, _, _⟩ ::
          ⟨.rbrace, _, _⟩ :: ⟨.rbrace, _, _⟩ :: xs =>
          if op == w!"in" && bb == w!"mathbb" then some xs else none
        | ⟨.msym 61, _, _⟩ :: ⟨.mnum c, _, _⟩ :: ⟨.rbrace, _, _⟩ :: ⟨.msym 94, _, _⟩ :: xs =>
          match xs with
          | ⟨.lbrace, _, _⟩ :: ⟨.cmd inf, _, _⟩ :: ⟨.rbrace, _, _⟩ :: ys
          | ⟨.cmd inf, _, _⟩ :: ys => if c ≤ 1 && inf == w!"infty" then some ys else none
          | _ => none
        | _ => none
      match rest with
      | ⟨.msym 94, _, _⟩ :: _ | ⟨.msym 95, _, _⟩ :: _ => none
      | _ => some rest
    match t.tok, ts with
    | .msym 40, ⟨.mvar a, pa, ma⟩ :: ⟨.msym 95, p9, m9⟩ :: i :: ⟨.msym 41, pc, mc⟩ :: ⟨.msym 95, _, _⟩ :: rest =>
      match rangeEnd i rest with
      | none => t :: seqRanges f ts
      | some rest => t :: ⟨.mvar a, pa, ma⟩ :: ⟨.msym 95, p9, m9⟩ :: i :: ⟨.msym 41, pc, mc⟩ :: seqRanges f rest
    -- (`\{q_k\}_{k\in\mathbb{N}}`: the same sequence in braces, `(q_k)`)
    | .csym 123, ⟨.mvar a, pa, ma⟩ :: ⟨.msym 95, p9, m9⟩ :: i :: ⟨.csym 125, pc, mc⟩ :: ⟨.msym 95, _, _⟩ :: rest =>
      match rangeEnd i rest with
      | none => t :: seqRanges f ts
      | some rest => ⟨.msym 40, t.pos, t.math⟩ :: ⟨.mvar a, pa, ma⟩ :: ⟨.msym 95, p9, m9⟩ :: i :: ⟨.msym 41, pc, mc⟩ :: seqRanges f rest
    | _, _ => t :: seqRanges f ts

/-- Replace the words of the article's conventions in the text of a sentence (not
after `strictly` or `non`: `strictly increasing` keeps its meaning). -/
def rewriteWords (aliases : List (List Codes × List Tok)) : Nat → Option Tok → List PTok → List PTok
  | 0, _, ts => ts
  | _ + 1, _, [] => []
  | f + 1, prev, t :: ts =>
    let guarded := match prev with
      | some (.word w) => Grammar.lower w == w!"strictly" || Grammar.lower w == w!"non"
      | some (.punct 45) => true
      | _ => false
    let hit := if t.math || guarded then none else aliases.findSome? fun (ws, repl) =>
      let n := ws.length
      let here := (t :: ts).take n
      if here.length == n && (here.zip ws).all (fun (p, w) => match p.tok with
          | .word v => Grammar.lower v == w
          | _ => false) then some (n, repl) else none
    match hit with
    | some (n, repl) =>
      repl.map (fun r => (⟨r, t.pos, false⟩ : PTok)) ++ rewriteWords aliases f none ((t :: ts).drop n)
    | none => t :: rewriteWords aliases f (some t.tok) ts

/-- `On the event $φ$, [we have] $ψ$`: for all values of the sample, `φ` implies `ψ`
(the formula `\@onevent{φ}{ψ}`, which the vocabulary of the unit square reads with the two
sequences `U`, `V` of a sample). The words become `we have` before that formula. -/
def onEvent : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    let isW (p : PTok) (w : Codes) : Bool := !p.math && (match p.tok with | .word v => Grammar.lower v == w | _ => false)
    let hit : Option (List PTok × List PTok × List PTok) :=
      match ts with
      | a :: b :: o :: rest =>
        if isW t w!"on" && isW a w!"the" && isW b w!"event" && o.tok == .mopen then
          let phi := rest.takeWhile (·.tok != .mclose)
          let r1 := rest.drop (phi.length + 1)
          let r1 := match r1 with | c :: r => if c.tok == .punct 44 then r else r1 | [] => r1
          let r1 := match r1 with
            | x :: y :: r => if isW x w!"we" && isW y w!"have" then r else r1
            | _ => r1
          match r1 with
          | o2 :: r2 =>
            if o2.tok == .mopen then
              let psi := r2.takeWhile (·.tok != .mclose)
              if phi.isEmpty || psi.isEmpty || psi.length == r2.length then none
              else some (phi, psi, r2.drop (psi.length + 1))
            else none
          | [] => none
        else none
      | _ => none
    match hit with
    | some (phi, psi, rest) =>
      let m (k : Tok) : PTok := ⟨k, t.pos, true⟩
      [⟨.word w!"we", t.pos, false⟩, ⟨.word w!"have", t.pos, false⟩, ⟨.mopen, t.pos, false⟩, m (.cmd w!"@onevent"), m .lbrace] ++
        phi ++ [m .rbrace, m .lbrace] ++ psi ++ [m .rbrace, ⟨.mclose, t.pos, false⟩] ++ onEvent f rest
    | none => t :: onEvent f ts

end Notation

namespace Compile


def intervalPred (lo hi : Tm) : Tm := .lam .real .tt (Elab.interval lo hi (.loc 0))

/-- A closed constant bound (numerals and their negations). -/
def constTm : MT → Option Tm
  | .num n => some (.num n)
  | .neg (.num n) => some (.neg (.num n))
  | .frac (.num a) (.num b) => some (.div (.num a) (.num b))
  | _ => none

def isPair : Option MT → Option (MT × MT)
  | some (.tuple [a, b]) => some (a, b)
  | _ => none

def wordsOf (cs : List Chunk) : List Codes := cs.filterMap fun c => match c with | .w w => some w | _ => none
def mathsOf (cs : List Chunk) : List (List MTok) := cs.filterMap fun c => match c with | .m t => some t | _ => none

def lookupWords (tbl : List (List Codes × Nat)) (ws : List Codes) : Option Nat := tbl.lookup ws

/-! ## Noun phrases

A noun phrase is read compositionally: prenominal modifiers of the vocabulary,
a head noun (a vocabulary noun, a class the article defined, or a variable with a
signature `$f:A\to B$`), at most one variable (possibly with a membership
`$C\in\CC$`), and postnominal modifiers of the vocabulary. Its meaning is the
conjunction of the predicates of its parts. Every chunk must be read. -/

/-- `(a_n)`, `(a_n)_{n\ge1}`, `(a_n)_{n\in\mathbb{N}}`, `(a_n)_{n=1}^{\infty}`: a sequence
written by its term (the name `a`). -/
def seqVarName (ts : List MTok) : Option Codes := do
  let .sym 40 :: rest := ts | none
  let inner := rest.takeWhile (· != .sym 41)
  let after := rest.drop (inner.length + 1)
  guard (rest.length > inner.length && after.isEmpty)
  match Math.parseFormula inner with
  | some (.sub (.id a) (.id _)) => some a
  | _ => none

/-- The name of a variable chunk: a letter, a command (`\gamma`), `\hat x`, or a letter
with a subscript that is a letter or a number (`d_0`, `n_k`: the name a bound on it
binds, as in `$d_0\ge1$`). -/
def varName : List MTok → Option Codes
  | [.id v] => some v
  | [.cmd c] => some ([92] ++ c)
  | ts => match Grammar.hatName ts with
    | some (v, []) => some v
    | _ => (seqVarName ts) <|> Grammar.subNameOf ts

/-- `matchPhrase`, whatever the phrase and the chunks begin with. -/
def matchPhraseGo : Phrase → List Chunk → Option (Option (List MTok) × List Chunk)
  | [], cs => some (none, cs)
  | .w [45] :: ps, .p 45 :: cs => matchPhraseGo ps cs
  | .w [44] :: ps, .p 44 :: cs => matchPhraseGo ps cs
  | .w [47] :: ps, .p 47 :: cs => matchPhraseGo ps cs
  -- (`$n$-th` for `$n$th`)
  | .w w :: ps, .p 45 :: .w v :: cs => if v == w && Notation.ordinalSuffix w then matchPhraseGo ps cs else none
  | .w w :: ps, .w v :: cs => if v == w then matchPhraseGo ps cs else none
  | .m t :: ps, .m u :: cs => if t == u then matchPhraseGo ps cs else none
  | .v :: ps, .m u :: cs =>
    -- a variable (with or without membership) fills the slot
    match matchPhraseGo ps cs with
    | some (none, r) => some (some u, r)
    | _ => matchPhraseGo ps (.m u :: cs)
  | .v :: ps, cs => matchPhraseGo ps cs
  | _, _ => none

/-- Match a vocabulary phrase at the start of `cs`. The variable slot matches a
variable chunk (returned) or nothing. -/
def matchPhrase (ps : Phrase) (cs : List Chunk) : Option (Option (List MTok) × List Chunk) :=
  match Notation.startsApart ps cs with
  | true => none
  | false => matchPhraseGo ps cs

/-- The entries of `all`, in their order, that may have a phrase that begins at `cs`: those that are
left out have none (`matchPhrase`). `t` are the entries by their words (`Generic.phrases`) without
those of `more`, which come after them. -/
def mayBegin {α : Type} (t : PhraseTree α) (more all : List α) : List Chunk → List α
  | .w w :: _ => t.beginning w ++ more
  | .m _ :: _ | [] => t.noWord.map (·.2) ++ more
  | _ => all

/-- The entries of `G.kinds` that may begin at `cs` (`mayBegin`). -/
def kindsAt (G : Generic) (cs : List Chunk) : List Noun :=
  match G.phrases with | some P => mayBegin P.kinds P.moreKinds G.kinds cs | none => G.kinds

/-- The entries of `G.kindMods` that may begin at `cs` (`mayBegin`). -/
def kindModsAt (G : Generic) (cs : List Chunk) : List Modifier :=
  match G.phrases with | some P => mayBegin P.kindMods P.moreKindMods G.kindMods cs | none => G.kindMods

/-- The entries of `G.nouns` that may begin at `cs` (`mayBegin`). -/
def nounsAt (G : Generic) (cs : List Chunk) : List Noun :=
  match G.phrases with | some P => mayBegin P.nouns P.moreNouns G.nouns cs | none => G.nouns

/-- The entries of `G.mods` that may begin at `cs` (`mayBegin`). -/
def modsAt (G : Generic) (cs : List Chunk) : List Modifier :=
  match G.phrases with | some P => mayBegin P.mods P.moreMods G.mods cs | none => G.mods

/-- The words `ws` joined by spaces, in quotes. -/
def quoted (ws : List Codes) : Codes :=
  -- (a hyphen joins the words around it: `$C^*$-algebra`)
  let rec go : List Codes → Codes
    | a :: h :: rest => if h == w!"-" then a ++ h ++ go rest else a ++ [32] ++ go (h :: rest)
    | [a] => a
    | [] => []
  [34] ++ go ws ++ [34]

/-- The fields of entries, for messages: `core`, `numbers and analysis`. -/
def fieldsText (fs : List Codes) : Codes :=
  ((fs.map fun f => if f.isEmpty then w!"core" else f).eraseDups.intersperse w!" and ").flatten

/-- The one meaning of a phrase among the vocabulary entries that match it (each
with the chunks after it): the longest matches count, and entries with the same
key (type and meaning) are one meaning. Several meanings are an error that names
their fields: the article must say which one it means. -/
def theMeaning {α β : Type} [BEq β] (key : α → β) (field : α → Codes) (cs : List Chunk)
    (cands : List (α × List Chunk)) : M (Option (α × List Chunk)) := do
  match (cands.map (·.2.length)).min? with
  | none => pure none
  | some k =>
    let best := cands.filter (·.2.length == k)
    let distinct := best.foldl (fun acc c => if acc.any (fun d => key d.1 == key c.1) then acc else acc ++ [c]) []
    match distinct with
    | [c] => pure (some c)
    | _ =>
      let ws := wordsOf (cs.take (cs.length - k))
      fail E.ambiguous (quoted ws ++ w!" has several meanings (in " ++
        fieldsText (distinct.map (field ·.1)) ++ [41])

/-- `theMeaning`, where the entries with the words that the type of their arguments does
not fit are left out first (`fits` elaborates them; nothing it changes is kept): `the
inverse of $A$` is the inverse of a matrix for a matrix `A` and of a permutation for a
permutation, in a vocabulary that has both. Several meanings that fit are an error. -/
def theMeaningBy {α β : Type} [BEq β] (key : α → β) (field : α → Codes) (fits : α → M Unit)
    (cs : List Chunk) (cands : List (α × List Chunk)) (defn : Bool := false) (rethrow : Bool := false) :
    M (Option (α × List Chunk)) := do
  match (cands.map (·.2.length)).min? with
  | none => pure none
  | some k =>
    let best := cands.filter (·.2.length == k)
    let distinct := best.foldl (fun acc c => if acc.any (fun d => key d.1 == key c.1) then acc else acc ++ [c]) []
    match distinct with
    | [c] => pure (some c)
    | _ =>
      let st ← get
      let fit ← distinct.filterM fun c => do
        let ok ← tryCatch (do fits c.1; pure true) fun _ => pure false
        set st
        pure ok
      match fit with
      | [c] => pure (some c)
      | [] =>
        let ws := wordsOf (cs.take (cs.length - k))
        -- (none fits: the reason the first one does not, `unknown notation`)
        if rethrow then
          if let some c := distinct.head? then
            fits c.1
            set st
        -- (a definition whose letters have no type yet: the noun before a letter gives it)
        if defn then
          fail E.finding (quoted ws ++ w!" has a meaning for each kind of argument (in " ++
            fieldsText (distinct.map (field ·.1)) ++
            w!"): say the kind of the argument with a noun before its letter (… of a permutation $\\sigma$)")
        else
          fail E.ambiguous (quoted ws ++ w!" has several meanings (in " ++
            fieldsText (distinct.map (field ·.1)) ++ [41])
      | _ =>
        let ws := wordsOf (cs.take (cs.length - k))
        fail E.ambiguous (quoted ws ++ w!" has several meanings (in " ++
          fieldsText (distinct.map (field ·.1)) ++ [41])

/-- Words of a noun, matched against the article's noun table (longest first). -/
def matchWords (tbl : List (List Codes × Nat)) (cs : List Chunk) : Option (Nat × List Chunk) :=
  let ws := cs.takeWhile (fun c => match c with | .w _ => true | _ => false)
  let words := ws.filterMap (fun c => match c with | .w w => some w | _ => none)
  let rec go : Nat → Option (Nat × List Chunk)
    | 0 => none
    | k + 1 =>
      match tbl.lookup (words.take (k + 1)) with
      | some i => some (i, cs.drop (k + 1))
      | none => go k
  go words.length

/-- The words at the front of a phrase that the article or its vocabulary know: the
modifiers before a noun and the noun (`finite set` in `finite set with at least two
elements`). The result is these words, whether a noun is among them, and the words
after them. A finding names a noun as unknown only if it is. -/
def knownHead (V : Vocab) (own : List (List Codes × Nat)) (ws : List Codes) :
    List Codes × Bool × List Codes :=
  let shortest (rs : List (List Chunk)) : Option (List Chunk) :=
    rs.foldl (fun best r => match best with
      | some b => if r.length < b.length then some r else some b
      | none => some r) none
  -- (the longest noun at the front: of the article, or of the vocabulary)
  let nounAt (cs : List Chunk) : Option (List Chunk) :=
    shortest (((matchWords own cs).map (·.2)).toList ++ V.nouns.filterMap fun n =>
      ((matchPhrase n.sing cs) <|> (matchPhrase n.plural cs)).bind fun (_, r) =>
        if r.length < cs.length then some r else none)
  let modAt (cs : List Chunk) : Option (List Chunk) :=
    match cs with
    | .w w :: r => if w == w!"fixed" || w == w!"arbitrary" || w == w!"given" then some r else
      shortest (V.mods.filterMap fun m => if m.prenominal then
          (matchPhrase m.phrase cs).bind fun (v, r) =>
            if v.isNone && r.length < cs.length then some r else none
        else none)
    | _ => none
  let rec go : Nat → List Chunk → Bool × List Chunk
    | 0, cs => (false, cs)
    | f + 1, cs =>
      match nounAt cs with
      | some r => (true, r)
      | none =>
        match modAt cs with
        | some r => go f r
        | none => (false, cs)
  let (noun, rest) := go 6 (ws.map Chunk.w)
  (ws.take (ws.length - rest.length), noun, wordsOf rest)

/-- The finding for a phrase that was not read as a noun phrase. If its noun is known,
the noun is not what stopped the sentence: the finding says which words were read and
which were not. -/
def nounFinding (V : Vocab) (own : List (List Codes × Nat)) (e : Err) : Err :=
  let ws := (e.detail.splitOn 32).filter (!·.isEmpty)
  let (head, noun, rest) := knownHead V own ws
  if head.isEmpty then e
  else if noun && rest.isEmpty then
    ⟨E.nounWords, quoted head ++ w!" is a noun of the vocabulary, but this use of it is not read"⟩
  else if noun then
    ⟨E.nounWords, quoted head ++ w!" is read, but not the words after it (" ++ quoted rest ++ [41]⟩
  else if rest.isEmpty then
    ⟨E.nounWords, quoted head ++ w!" has no noun here: say what it qualifies (every positive integer $n$)"⟩
  else e

def conjPreds (ty : Ty) : List Tm → Option Tm
  | [] => none
  | [p] => some p
  -- (a predicate may use the variables bound before: under the new binder they
  -- are one further out)
  | ps => some (.lam ty .tt (Elab.conjAll (ps.map fun p => Tm.app (shift 1 0 p) (.loc 0))))

/-- An endpoint of an interval domain: a numeral, or a term in the scope `sc` of
the binders before it (`g_*`, or `x` in `e\in[0,x]`). -/
def closedBound (m : MT) (sc : Scope := []) : M Tm := do
  match constTm m with
  | some t => pure t
  | none => match Elab.constMT m with
    | some t => pure t
    | none => do
      let (t, ty) ← Elab.term 100000 sc none m
      coerce t ty .real

/-- The type and predicate of a domain formula (`[0,1]`, `[-1,1]`, `\CC`). The ends
of an interval may use the binders `sc` before it; the predicate is a term in `sc`. -/
def domainOf (calculus : Bool) (d : MT) (sc : Scope := []) : M (Ty × Option Tm) := do
  -- an interval that is a type of the article's vocabulary (`[0,1]` in `unitsquare`)
  if let some iv ← (if calculus then pure none else Elab.intervalType d) then return (iv.ty, none)
  match d with
    | .interval lo hi => do
      let l ← closedBound lo sc
      let h ← closedBound hi sc
      pure (.real, some (intervalPred (shift 1 0 l) (shift 1 0 h)))
    | .ival lo hi lopen ropen => do
      let l ← if Elab.isInfty false lo then (if lopen then pure none else fail E.unsupported)
        else some <$> closedBound lo sc
      let h ← if Elab.isInfty true hi then (if ropen then pure none else fail E.unsupported)
        else some <$> closedBound hi sc
      pure (.real, some (.lam .real .tt (Elab.rayTm (l.map (shift 1 0)) (h.map (shift 1 0)) lopen ropen (.loc 0))))
    | .tuple [lo, hi] => do
      -- an open interval, whose ends may use the variables bound before (`(0,c)`)
      let l ← if Elab.isInfty false lo then pure none else some <$> closedBound lo sc
      let h ← if Elab.isInfty true hi then pure none else some <$> closedBound hi sc
      pure (.real, some (.lam .real .tt (Elab.rayTm (l.map (shift 1 0)) (h.map (shift 1 0)) true true (.loc 0))))
    -- `A\subseteq X` as a binder: the subsets of `X`, a set of numbers or of the elements of a
    -- structure (`Let $X$ be a topological space and let $A\subseteq X$.`)
    | .app (.id sub) [x] =>
      if sub != w!"@subsets" && sub != w!"@psubsets" then do
        let (p, t) ← Elab.term 100000 sc none d
        match t with
        -- (all of a type built from one argument, `$\mathrm{Kar}(C)$`: nothing is asked)
        | .fn a .prop => pure (a, match p with | .lam (.tvar _) .tt .tt => none | _ => some p)
        | _ => fail E.unsupported
      else do
        let (xt, xty) ← Elab.term 100000 sc none x
        let .fn a .prop := xty | fail E.type
        let inside : Tm := .all a (.imp (.app (.loc 1) (.loc 0)) (.app (shift 2 0 xt) (.loc 0)))
        -- (`A\subsetneq X`: a subset other than `X`)
        let body : Tm := if sub == w!"@psubsets" then .and inside (.not (.eq (.loc 0) (shift 1 0 xt))) else inside
        pure (.fn a .prop, some (.lam (.fn a .prop) .tt body))
    | .id n => do
      -- the real numbers, and all the elements of a vocabulary's type (`\mathbb{C}`)
      if n == w!"\\mathbb{R}" then pure (.real, none) else
      if let some t ← Elab.categorySort sc n then pure (t, none) else
      if let some s := (← get).vocab.symbols.find? (fun s => s.sym == n && s.const.isNone) then
        pure (s.ty, none) else
      -- (a type that a sentence binds: `Let $G$ be a group`, then `$g\in G$`)
      if let some (_, .kind k) := Elab.lookupLocal sc n then pure (.tvar k, none) else
      -- (a set that a sentence binds: `Let $U$ be an open set`, then `there is $x\in U$`)
      if let some (i, .fn a .prop) := Elab.lookupLocal sc n then pure (a, some (.loc i)) else
      -- (an element of the domain of a set of sets: the set that it is)
      match ← Elab.domainSet sc n with
      | some (p, a) => pure (a, some p)
      | none =>
      match ← lookupGlob n, Elab.builtinConst n with
      | none, some (p, .fn .real .prop) => pure (.real, some p)
      | _, _ =>
      let (i, g) ← liftO (← lookupGlob n) E.undefined n
      match g.ty with
      | .fn a .prop => pure (a, some (.glob i))
      | _ =>
        -- (a set that a result defines among its variables, `Let $A=\{x\in X:f(x)=x\}$.`:
        -- the set at these variables)
        let (t, ty, _) ← tryCatch (Elab.withImplicit sc i g) fun _ => fail E.type n
        match ty with
        | .fn a .prop => pure (a, some t)
        | _ => fail E.type n
    | .sup (.id r) e =>
      -- `u\in\mathbb{R}^n` with the field `vectors`: the vectors of dimension `n`
      let V := (← get).vocab
      let rn := V.notions.find? fun n =>
        (n.name.filterMap fun p => match p with | .w w => some w | _ => none) == [w!"set", w!"of", w!"vectors", w!"in"]
      -- `Q\in\mathbb{R}^{m\times n}` with the field `matrices`: the matrices of that size
      let rmn := V.notions.find? fun n =>
        (n.name.filterMap fun p => match p with | .w w => some w | _ => none) == [w!"set", w!"of", w!"matrices"]
      if let (true, some n, MT.app (.id tm) [a, b]) := (r == w!"\\mathbb{R}", rmn, e) then
        if tm == w!"\\times" then
          let .fn .real (.fn .real (.fn mt .prop)) := n.ty | fail E.unsupported
          let at_ ← Elab.asReal (← Elab.term 100000 sc none a)
          let bt ← Elab.asReal (← Elab.term 100000 sc none b)
          return (mt, some (.app (Notation.headBeta 4 (.app n.value at_)) bt))
      -- `x\in\mathbb{R}_{\ge0}^n`, `\mathbb{R}_+^n`, `\mathbb{R}_{>0}^n`: the vectors of dimension
      -- `n` that are at least (or more than) `0`, in the order of the vectors
      let orthant : Option Rel :=
        if [w!"\\mathbb{R}_{\\ge0}", w!"\\mathbb{R}_{\\geq0}", w!"\\mathbb{R}_+", w!"\\mathbb{R}_{+}"].contains r then some .ge
        else if [w!"\\mathbb{R}_{>0}", w!"\\mathbb{R}_{++}"].contains r then some .gt else none
      if let (some rel, some n) := (orthant, rn) then
        let .fn .real (.fn vt .prop) := n.ty | fail E.unsupported
        let (et, ety) ← Elab.term 100000 sc none e
        if ety != .real then fail E.type
        let sign ← Elab.relTm rel (.loc 0, vt) (.num 0, .real)
        return (vt, some (.lam vt .tt (.and (.app (shift 1 0 (.app n.value et)) (.loc 0)) sign)))
      match (if r == w!"\\mathbb{R}" then rn else none) with
      | some n =>
        let .fn .real (.fn vt .prop) := n.ty | fail E.unsupported
        let (et, ety) ← Elab.term 100000 sc none e
        if ety != .real then fail E.type
        pure (vt, some (.app n.value et))
      | none => do
        let (p, t) ← Elab.term 100000 sc none d
        match t with
        -- (all of a type that the article binds, `$C^{\mathrm{op}}$`: nothing is asked)
        | .fn a .prop => pure (a, match p with | .lam (.tvar _) .tt .tt => none | _ => some p)
        | _ => fail E.unsupported
    | _ => do
      -- any other set of real numbers: `\mathbb{R}\setminus\{0\}`, `\{x\in A : …\}`; or a
      -- class of the article with its parameter (`\mathcal M_\beta`)
      let (p, t) ← Elab.term 100000 sc none d
      match t with
      -- (all of a type that the article binds, `$X\times Y$`: nothing is asked)
      | .fn a .prop => pure (a, match p with | .lam (.tvar _) .tt .tt => none | _ => some p)
      | _ => fail E.unsupported

/-- The predicate of a sequence whose terms, for the integers from `l` to `h`, satisfy
`p`: `fun x => ∀ i, i ∈ ℤ ∧ l ≤ i ≤ h → p (x i)`. `l` and `h` are shifted by `k` into
the scope of `i` (2 for terms of the scope the predicate is stated in, 3 for terms of the
scope outside its variable); `p` is a term of that scope or the predicate of an element
stated where its variable is bound. -/
def seqPred (k : Nat) (l h : Tm) (p : Option Tm) (et : Ty := .real) : Tm :=
  let i := Tm.loc 0
  let range := Tm.and (.app (.prim .isInt) i) (.and (.le (shift k 0 l) i) (.le i (shift k 0 h)))
  let elem := match p with
    | some p => Tm.app (shift 2 0 p) (.app (.loc 1) i)
    | none => .tt
  .lam (.fn .real et) .tt (.all .real (.imp range elem))

/-- The type and predicate of the domain of the variables `vs` of a binder: `domainOf`,
or, for a sequence (`x_1,\ldots,x_n\in A`, `@seq lo hi A`), a real function whose terms
`x_i`, for the integers `i` from `lo` to `hi`, are in `A`. The sequences are recorded
(and the other variables forgotten as sequences). -/
def binderDomain (vs : List Codes) (d : MT) (sc : Scope := []) : M (Ty × Option Tm) := do
  match d with
  | .app (.id s) [lo, hi, d'] =>
    if s != w!"@seq" then domainOf false d sc else do
    let (ty, p) ← domainOf true d' sc
    -- (numbers, or elements of a structure: `v_1,\ldots,v_n\in V`)
    if ty != .real && !Elab.isBase ty then fail E.unsupported
    let l ← closedBound lo sc
    let h ← closedBound hi sc
    modify fun st => { st with seqs := vs.map (·, lo, hi) ++ st.seqs.filter fun e => !vs.contains e.1 }
    pure (.fn .real ty, some (seqPred 2 l h p ty))
  | _ => do
    modify fun st => { st with seqs := st.seqs.filter fun e => !vs.contains e.1 }
    -- (`f\in C([0,1])`, `f\in C^1(D)`: a function on `D`, as `f\colon D\to\mathbb{R}`; its
    -- adjectives are said on `D`)
    let space? : Option MT := match d with
      | .app (.id c) [dm] => if c == [67] then some dm else none
      | .app (.sup (.id c) (.num 1)) [dm] => if c == [67] then some dm else none
      | .mul (.sup (.id c) (.num 1)) dm => if c == [67] then some dm else none
      | _ => none
    let r ← domainOf false d sc
    if let some dm := space? then
      -- (a set of real numbers as `D`; where `[0,1]` is a type of the vocabulary, the
      -- functions are of that type, and their adjectives are said on it anyway)
      let (dty, dp) ← domainOf false dm sc
      if dty == .real && dp.isNone then fail E.unsupported
      if dty == .real && r.1 == Ty.rfun then
        let st ← get
        let entries : List (Nat × Codes × MT × MT) := vs.map fun v => (st.curEnv, v, dm, MT.id w!"\\mathbb{R}")
        set { st with sigDoms := entries ++ st.sigDoms.filter (fun (e : Nat × Codes × MT × MT) => !vs.contains e.2.1) }
    pure r

def lamWrap : List Ty → Tm → Tm
  | [], b => b
  | t :: ts, b => .lam t .tt (lamWrap ts b)

/-- Functions of arguments with the given domains (a predicate each, or none). -/
def lamWrapD : List (Ty × Option Tm) → Tm → Tm
  | [], b => b
  | (t, p) :: ts, b => .lam t (match p with | some p => .app p (.loc 0) | none => .tt) (lamWrapD ts b)

/-! ### Natural domains

`T_w(x)\coloneqq\begin{cases}…\end{cases}` and `\Delta(x,z)\coloneqq\varphi(x)+\psi(z)-c(x,z)`
say nothing about `x` and `z`. An argument without a stated domain ranges over the values
at which the definition says something: where one of its cases applies, and where the
functions on its right side are defined. -/

/-- The conditions of a definition by cases without an `otherwise`. -/
def caseConds : Tm → Option (List Tm)
  | .cases c _ rest => (caseConds rest).map (c :: ·)
  | .undef _ => some []
  | _ => none

/-- What the body of a definition asks of its arguments. -/
def naturalConds (v : Tm) : List Tm :=
  match caseConds v with
  | some (c :: cs) => [cs.foldl (fun acc q => Tm.or acc q) c]
  | _ => (Tm.conjuncts (Tm.defined v)).filter fun c => match c with
      | .imp _ _ | .all _ _ | .not .tt => false
      | _ => true

/-- Remove the `l` innermost variables from a term that does not mention them. -/
def lowerBy : Nat → Tm → Tm
  | 0, t => t
  | l + 1, t => lowerBy l (Tm.subst (.num 0) 0 t)

/-- The natural domains of the `n` innermost variables of the body `v` (the arguments of a
definition, the last one innermost), for those that have none in `given`: a condition of
`v` is a condition on the last argument that it mentions. -/
def naturalPreds (given : List (Ty × Option Tm)) (v : Tm) : List (Ty × Option Tm) :=
  let n := given.length
  let conds := naturalConds v
  given.zipIdx.map fun ((ty, p), j) =>
    match p with
    | some _ => (ty, p)
    | none =>
      if ty != .real then (ty, none) else
      let l := n - 1 - j
      let mine := conds.filterMap fun c =>
        let low := lowerBy l c
        -- (it mentions none of the later arguments, and it mentions this one)
        if Tm.shift l 0 low == c && Tm.shift 1 0 (Tm.subst (.num 0) 0 low) != low then some low else none
      if mine.isEmpty then (ty, none)
      else (ty, some (.lam ty .tt (Tm.shift 1 1 (Elab.conjAll mine))))

def tyWrap : List Ty → Ty → Ty
  | [], r => r
  | t :: ts, r => .fn t (tyWrap ts r)

/-- The factors of a domain of several variables: `\mathbb{R}^3` is three copies of
`\mathbb{R}`, `A\times B` is `A` and `B`; any other domain is one factor. A function
on it is curried: `f:\mathbb{R}^2\to\mathbb{R}` has type `ℝ → ℝ → ℝ`, and `f(x,y)` applies
it to `x` and then to `y`. -/
def domainsOf (calculus : Bool) (d : MT) (sc : Scope := []) : M (List (Ty × Option Tm)) := do
  match d with
  | .sup base (.num n) =>
    if 2 ≤ n && n ≤ 8 then do
      let f ← domainOf calculus base sc
      pure (List.replicate n f)
    else pure [← domainOf calculus d sc]
  | .app (.id t) [a, b] =>
    if t == w!"\\times" then do
      -- (the product of two types that the result has bound as a type: one domain, of pairs)
      let st0 ← get
      let whole : Option (Ty × Option Tm) ← tryCatch (do
          let r ← domainOf calculus d sc
          match r.1 with
          | .tvar k => if (← Elab.pairsOf k).isSome then pure (some r) else pure none
          | _ => pure none) fun _ => pure none
      match whole with
      | some r => pure [r]
      | none =>
        set st0
        pure ((← domainsOf calculus a sc) ++ (← domainsOf calculus b sc))
    else pure [← domainOf calculus d sc]
  | _ => pure [← domainOf calculus d sc]
termination_by sizeOf d

/-- A field of a signature `u:\mathbb{R}^3\times[0,1)\to\mathbb{R}^3`: its description
and its type (the component index first for a vector field), when the domain has at
least two coordinates; `\mathbb{R}^n\times I` has `n` spatial coordinates and a time. -/
def fieldSig (d c : MT) (sc : Scope := []) : M (Option (FieldInfo × Ty)) := do
  let groups := match d with
    | .app (.id t) [a, b] => if t == w!"\\times" then [a, b] else [d]
    | _ => [d]
  let some (sp, tm) := (match groups with
      | [a] => some (a, none)
      | [a, b] => some (a, some b)
      | _ => none) | pure none
  -- the torus `\mathbb{T}^n`: periodic functions on `ℝⁿ`
  let (sp, periodic) : MT × Bool := match sp with
    | .sup (.id t) (.num n) => if t == w!"\\mathbb{T}" then (.sup (.id w!"\\mathbb{R}") (.num n), true) else (sp, false)
    | _ => (sp, false)
  let sds ← domainsOf true sp sc
  let tds ← match tm with
    | some b => domainsOf true b sc
    | none => pure []
  if tds.length > 1 || sds.any (·.1 != .real) || tds.any (·.1 != .real) then return none
  let dim ← match c with
    | .sup (.id r) (.num m) => if r == w!"\\mathbb{R}" && 2 ≤ m then pure m else return none
    | .id r => if r == w!"\\mathbb{R}" then pure 1 else return none
    | _ => return none
  let info : FieldInfo := { dim, space := sds.length, time := tds.length == 1, doms := (sds ++ tds).map (·.2), periodic }
  if info.coords < 2 then return none
  let coordTy := tyWrap (List.replicate info.coords .real) .real
  pure (some (info, if 1 < dim then .fn .real coordTy else coordTy))

/-- The set of points of a field's domain, as a curried predicate. -/
def domainSet (i : FieldInfo) : Tm :=
  let k := i.coords
  let body := Elab.conjAll ((i.doms.zip (List.range k)).filterMap fun (d, j) => d.map fun p => Tm.app p (.loc (k - 1 - j)))
  (List.range k).foldl (fun acc _ => Tm.lam .real .tt acc) body

/-- A component `c` of a periodic field has period 1 in each spatial coordinate. -/
def periodicTm (i : FieldInfo) (c : Tm) : Tm :=
  let k := i.coords
  let args := (List.range k).map fun l => Tm.loc (k - 1 - l)
  let moved (j : Nat) := (List.range k).map fun l => if l == j then Tm.add (.loc (k - 1 - l)) (.num 1) else .loc (k - 1 - l)
  let eqs := (List.range i.space).map fun j => Tm.eq (applyN (shift k 0 c) (moved j)) (applyN (shift k 0 c) args)
  (List.range k).foldl (fun acc _ => Tm.all .real acc) (Elab.conjAll eqs)

/-- A component `c` of a periodic field vanishes outside a compact time interval
inside `(0,∞)`: there are `0 < a ≤ b` with `c = 0` at every time outside `[a,b]`. -/
def timeSupportTm (i : FieldInfo) (c : Tm) : Tm :=
  let k := i.coords
  let args := (List.range k).map fun l => Tm.loc (k - 1 - l)
  -- under `a`, `b` and the `k` coordinates (the time last)
  let outside := Tm.or (.lt (.loc 0) (.loc (k + 1))) (.lt (.loc k) (.loc 0))
  let body := (List.range k).foldl (fun acc _ => Tm.all .real acc)
    (.imp outside (.eq (applyN (shift (k + 2) 0 c) args) (.num 0)))
  .ex .real (.ex .real (Elab.conjAll [.lt (.num 0) (.loc 1), .le (.loc 1) (.loc 0), body]))

/-- The components of a field (the bound variable `.loc 0`), as functions of the
coordinates. -/
def fieldComps (i : FieldInfo) (F : Tm) : List Tm :=
  if 1 < i.dim then (List.range i.dim).map fun c => Tm.app F (.num (c + 1)) else [F]

/-- A function space `C^\infty(D;\mathbb{R}^m)`, `C_c^\infty(D;\mathbb{R}^m)`, `C^\infty(D)`:
its domain, codomain and whether its functions have compact support in `D`. -/
def funSpace (ts : List MTok) : Option (MT × MT × Bool) := do
  let r ← match ts with | .id [67] :: r => some r | _ => none
  let (compact, r) := match r with
    | .sym 95 :: .id [99] :: r' => (true, r')
    | .sym 95 :: .lb :: .id [99] :: .rb :: r' => (true, r')
    | _ => (false, r)
  let r ← match r with
    | .sym 94 :: .cmd i :: r' => if i == w!"infty" then some r' else none
    | .sym 94 :: .lb :: .cmd i :: .rb :: r' => if i == w!"infty" then some r' else none
    | _ => none
  let inner ← match r with
    | .sym 40 :: r' => if r'.getLast? == some (.sym 41) then some r'.dropLast else none
    | _ => none
  let (dts, cts) := match inner.findIdx? (· == .sym 59) with
    | some j => (inner.take j, inner.drop (j + 1))
    | none => (inner, [MTok.id w!"\\mathbb{R}"])
  some (← Math.parseFormula dts, ← Math.parseFormula cts, compact)

/-- The binders of a noun phrase about fields and sets of points (`a force
$f\in C_c^\infty(\mathbb{R}^3\times(0,\infty);\mathbb{R}^3)$`, `a compact set
$K\subset\mathbb{R}^3$`, `smooth velocity and pressure fields $u,p$ on $D$`), which it
registers as fields; `none` for any other noun phrase. -/
def pdeNoun (np : List Chunk) : M (Option (List BindInfo)) := do
  let np := (kw [w!"a"] np <|> kw [w!"an"] np).getD np
  let ws := np.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
  let words := ws.filterMap fun c => match c with | .w w => some (Grammar.lower w) | _ => none
  let rest := np.drop ws.length
  let smooth := words.head? == some w!"smooth"
  let words := if smooth then words.drop 1 else words
  let register (n : Codes) (i : FieldInfo) : M Unit :=
    modify fun st => { st with fields := (n, i) :: st.fields }
  -- the predicate `smooth on the domain` of each component (of the variable `.loc 0`)
  let smoothPred (i : FieldInfo) (ty : Ty) (compactSupp : Bool) (smooth : Bool := true) : Tm :=
    let S := domainSet i
    let ps := (fieldComps i (.loc 0)).flatMap fun c =>
      (if smooth then [Tm.app (.app (.prim (.smoothN i.coords)) c) (shift 1 0 S)] else []) ++
      (if i.periodic then [periodicTm i c] else []) ++
      (if compactSupp then
        -- on a torus, compact support is in time
        (if i.periodic then (if i.time then [timeSupportTm i c] else [])
         else [Tm.app (.app (.prim (.compactSuppIn i.coords)) c) (shift 1 0 S)])
       else [])
    .lam ty .tt (Elab.conjAll ps)
  match rest with
  -- `NOUN $f\in C_c^\infty(D;\mathbb{R}^m)$`
  | [.m ts] =>
    match ts.findIdx? (· == .cmd w!"in"), ts.findIdx? (fun t => t == .cmd w!"subset" || t == .cmd w!"subseteq") with
    | some j, _ =>
      let some v := (match ts.take j with | [.id v] => some v | _ => none) | pure none
      let some (d, cod, compact) := funSpace (ts.drop (j + 1)) | pure none
      let labels := [w!"force", w!"function", w!"map", w!"field", w!"vector", w!"velocity"]
      if !words.all labels.contains then return none
      match ← fieldSig d cod with
      | some (i, ty) => do
        register v i
        pure (some [⟨v, ty, some (smoothPred i ty compact)⟩])
      | none => pure none
    -- `[compact] set $K\subset\mathbb{R}^n$`, `… $K\subset(-1/2,1/2)^3$` (in a box)
    | none, some j =>
      let some v := (match ts.take j with | [.id v] => some v | _ => none) | pure none
      let some dm := Math.parseFormula (ts.drop (j + 1)) | pure none
      let some (n, side) ← (match dm with
          | .sup (.id r) (.num n) =>
            if r == w!"\\mathbb{R}" then pure (some (n, none)) else pure none
          | .sup s (.num n) =>
            tryCatch (do
              let (ty, p) ← domainOf true s
              pure (if ty == .real then some (n, p) else none)) fun _ => pure none
          | _ => pure none) | pure none
      if n < 1 || 8 < n then return none
      let compact := words == [w!"compact", w!"set"] || words == [w!"compact", w!"subset"]
      if !(compact || words == [w!"set"] || words == [w!"subset"]) then return none
      let ty := Ty.setN n
      -- `K ⊆ Sⁿ`: under the set and its `n` points
      let inBox : List Tm := match side with
        | some p =>
          let xs := (List.range n).map fun l => Tm.loc (n - 1 - l)
          [(List.range n).foldl (fun acc _ => Tm.all .real acc)
            (.imp (applyN (.loc n) xs) (Elab.conjAll (xs.map fun x => Tm.app (shift (n + 1) 0 p) x)))]
        | none => []
      let conds := (if compact then [Tm.app (.prim (.isCompactN n)) (.loc 0)] else []) ++ inBox
      pure (some [⟨v, ty, if conds.isEmpty then none else some (.lam ty .tt (Elab.conjAll conds))⟩])
    | none, none => pure none
  -- `[smooth] velocity and pressure fields $u,p$ on $D$`, `a [smooth] vector field $u$ on $D$`
  | [.m vs, .w on, .m dts] =>
    if Grammar.lower on != w!"on" then return none
    -- the names, separated by commas: letters, or letters with a subscript (`P_{\mathrm{per}}`)
    let parts := (Grammar.topCommas (vs.length + 1) 0 [] vs []).filter (!·.isEmpty)
    let some names := parts.mapM (fun p => (Math.parseFormula p).bind Elab.symKey) | pure none
    let some d := Math.parseFormula dts | pure none
    -- the kinds: `velocity`, `vector`, `force` (vector fields), `pressure`, `scalar` (real)
    let some last := words.getLast? | pure none
    if !(last == w!"field" || last == w!"fields") then return none
    let kinds := (words.dropLast).filter (· != w!"and")
    let vectorKind (k : Codes) : Option Bool :=
      if k == w!"velocity" || k == w!"vector" || k == w!"force" then some true
      else if k == w!"pressure" || k == w!"scalar" then some false else none
    let some kinds := kinds.mapM vectorKind | pure none
    let kinds := if kinds.length == 1 then List.replicate names.length (kinds.getD 0 false) else kinds
    if kinds.length != names.length then return none
    let mut out : List BindInfo := []
    for (n, vec) in names.zip kinds do
      -- the codomain: `\mathbb{R}^n` for a vector field on `n`-dimensional space
      let spD := match d with
        | .app (.id t) [a, _] => if t == w!"\\times" then a else d
        | _ => d
      -- (the torus `\mathbb{T}^n` has `n` coordinates)
      let sp ← match spD with
        | .sup (.id t) (.num n) => if t == w!"\\mathbb{T}" then pure (List.replicate n (Ty.real, (none : Option Tm))) else domainsOf true spD
        | _ => domainsOf true spD
      let cod : MT := if vec then .sup (.id w!"\\mathbb{R}") (.num sp.length) else .id w!"\\mathbb{R}"
      let some (i, ty) ← fieldSig d cod | return none
      register n i
      out := out ++ [⟨n, ty, if smooth || i.periodic then some (smoothPred i ty false smooth) else none⟩]
    pure (some out)
  | _ => pure none

/-- A variable chunk: its name, and the domain of a membership `$x\in A$`. -/
def varChunk (ts : List MTok) (outer : Scope := []) : M (Codes × Option (Ty × Option Tm)) := do
  match varName ts with
  | some v => pure (v, none)
  | none =>
    match Grammar.binderMath ts with
    -- (the bound may use the variables bound outside: `every integer $b\ge b_0$`; like
    -- the conditions after `with`, its predicate is stated where the variable is bound,
    -- one binder further in than `outer`)
    | some ([v], dom) => do
      let (ty, p) ← domainOf false dom outer
      pure (v, some (ty, p.map (shift 1 0)))
    | _ => fail E.unsupported

/-- `v` is an index of a subscript in the tokens (`a_n`, `a_{n+1}`). -/
def indexedBy (v : Codes) : List MTok → Bool
  | .sym 95 :: .id w :: rest => w == v || indexedBy v rest
  | .sym 95 :: .lb :: rest =>
    let (inner, _) := (rest.span (· != .rb))
    inner.contains (.id v) || indexedBy v rest
  | _ :: rest => indexedBy v rest
  | [] => false

/-- The letters whose subscript in the formula mentions `v` (`x` of `x_n`, `x_{n+1}` for
`n`). -/
def basesIndexedBy (v : Codes) : Nat → MT → List Codes
  | 0, _ => []
  | k + 1, m => match m with
    | .sub b i =>
      (match b with | .id x => if (Elab.mtIds 16 i).contains v then [x] else [] | _ => basesIndexedBy v k b) ++
        basesIndexedBy v k i
    | .sup b e => basesIndexedBy v k b ++ basesIndexedBy v k e
    | .app g xs => basesIndexedBy v k g ++ xs.attach.flatMap (fun ⟨x, _⟩ => basesIndexedBy v k x)
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y => basesIndexedBy v k x ++ basesIndexedBy v k y
    | .neg x | .abs x => basesIndexedBy v k x
    | .chain x rs => basesIndexedBy v k x ++ rs.attach.flatMap (fun ⟨(_, y), _⟩ => basesIndexedBy v k y)
    | .limp x y | .land x y | .lor x y | .liff x y => basesIndexedBy v k x ++ basesIndexedBy v k y
    | .lnot x => basesIndexedBy v k x
    | _ => []

/-- `$φ$ [and $ψ$]`: the conditions after `with` in a noun phrase. `fresh`: whether a
letter names nothing where the phrase is read, so that `$φ$ for all $x\in A$ and $t\in B$`
with such a `t` in `φ` binds `t` as it binds `x` (a letter that names something there is a
variable bound before, and `$t\in B$` a condition on it). -/
def condsOf (fresh : Codes → Bool := fun _ => false) : Nat → List Chunk → List MT → List MT × List Chunk
  | 0, cs, acc => (acc.reverse, cs)
  | f + 1, cs, acc =>
    -- (`with $φ$ and $ψ$ for all $z\in A$`: both for every value)
    let both : Option (MT × List Chunk) := match cs with
      | .m t1 :: .w a :: .m t2 :: .w fo :: .w q :: .m b :: rest =>
        if a == w!"and" && fo == w!"for" && (q == w!"all" || q == w!"every" || q == w!"each") then
          match Math.parseFormula t1, Math.parseFormula t2, Grammar.binderMath b with
          | some m1, some m2, some (vs, d) => some (.quant true vs d (.conj [m1, m2]), rest)
          | _, _, _ => none
        else none
      | _ => none
    if let some (m, rest) := both then
      match rest with
      | .w w :: r' => if w == w!"and" then condsOf fresh f r' (m :: acc) else ((m :: acc).reverse, rest)
      | _ => ((m :: acc).reverse, rest)
    else
    -- (`with $a_n\to0$ as $n\to\infty$`: the limit along the index of the term)
    let asIdx : Option (MT × List Chunk) := match cs with
      | .m ts :: .w a :: .m [.id v, .cmd t, .cmd i] :: rest =>
        if a == w!"as" && t == w!"to" && i == w!"infty" && indexedBy v ts then
          (Grammar.seqLimitMT ts).map (·, rest)
        else none
      | _ => none
    match asIdx <|> Grammar.formula cs with
    | some (m0, r0) =>
      -- `with $a_n\ge0$ for all $n$`: the condition for every value of the variables
      -- (`for every real number $x$`, `for all integers $n$`: the noun's numbers)
      let nounDom (r : List Chunk) : Option (MT × List Chunk) :=
        let dom (ws : List Codes) (d : Codes) : Option (MT × List Chunk) :=
          (Grammar.kw ws r).map fun r' => (MT.id d, r')
        dom [w!"real", w!"numbers"] w!"\\mathbb{R}" <|> dom [w!"real", w!"number"] w!"\\mathbb{R}" <|>
        dom [w!"integers"] w!"\\mathbb{Z}" <|> dom [w!"integer"] w!"\\mathbb{Z}" <|>
        dom [w!"natural", w!"numbers"] w!"\\mathbb{N}" <|> dom [w!"natural", w!"number"] w!"\\mathbb{N}"
      let r0 : List Chunk := match (Grammar.kw [w!"for", w!"all"] r0 <|> Grammar.kw [w!"for", w!"every"] r0 <|>
          Grammar.kw [w!"for", w!"each"] r0) with
        | some r1 =>
          let domTs (d : MT) : List MTok := match d with | .id n => [.id n] | _ => []
          match nounDom r1 with
          -- (two of them: `for all real numbers $x$ and $y$`, `$x$, $y$`, `$x,y$`)
          | some (d, .m [.id a] :: .w n :: .m [.id b] :: r2) =>
            if n == w!"and" then [.w w!"for", .w w!"all", .m ([.id a, .sym 44, .id b, .cmd w!"in"] ++ domTs d)] ++ r2 else r0
          | some (d, .m [.id a] :: .p 44 :: .m [.id b] :: r2) =>
            [.w w!"for", .w w!"all", .m ([.id a, .sym 44, .id b, .cmd w!"in"] ++ domTs d)] ++ r2
          | some (d, .m [.id a, .sym 44, .id b] :: r2) =>
            [.w w!"for", .w w!"all", .m ([.id a, .sym 44, .id b, .cmd w!"in"] ++ domTs d)] ++ r2
          | some (d, .m [.id v] :: r2) => [.w w!"for", .w w!"all", .m ([.id v, .cmd w!"in"] ++ domTs d)] ++ r2
          | _ => r0
        | none => r0
      let (m, r) : MT × List Chunk := match (Grammar.kw [w!"for", w!"all"] r0 <|> Grammar.kw [w!"for", w!"every"] r0 <|>
          Grammar.kw [w!"for", w!"each"] r0) with
        | some (.m ts :: r1) =>
          match Grammar.binderMath ts with
          | some (vs, d) => (.quant true vs d m0, r1)
          | none => match varName ts with
            -- (an index of a sequence, `a_n` for all `n`, is a natural number)
            | some v =>
              let idx := match cs.head? with
                | some (.m ms) => indexedBy v ms
                | _ => false
              (.quant true [v] (.id (if idx then w!"\\mathbb{N}" else w!"\\mathbb{R}")) m0, r1)
            | none => (m0, r0)
        | _ => (m0, r0)
      -- (`for all $x\in A$ and $t\in B$`: the second variable of the quantifier, where `t`
      -- is a letter of the condition that names nothing yet. Read as a condition of its
      -- own, `$t\in B$` would make `t` a number that the sentence never introduces)
      let (m, r) : MT × List Chunk := match m, r with
        | .quant true vs d body, .w a :: .m ts :: r' =>
          if a != w!"and" then (m, r) else
          match Grammar.binderMath ts with
          | some (vs2, d2) =>
            -- (a letter of the condition: among its tokens)
            let toks : List MTok := match cs.head? with | some (.m ms) => ms | _ => []
            let written (v : Codes) : Bool := toks.contains (.id v) || (v.head? == some 92 && toks.contains (.cmd (v.drop 1)))
            if !vs2.isEmpty && vs2.all (fun v => fresh v && written v && !vs.contains v) then
              (.quant true vs d (.quant true vs2 d2 body), r')
            else (m, r)
          | none => (m, r)
        | _, _ => (m, r)
      -- `$φ$, $ψ$, or $χ$`: one of them
      match Grammar.orTail 6 r [] with
      | some (tl, r') =>
        let ms := tl.filterMap fun c => match c with
          | .m ts => Grammar.formula [.m ts] |>.map (·.1)
          | _ => none
        ((ms.foldl (fun a b => MT.lor a b) m :: acc).reverse, r')
      | none =>
      match r with
      -- (not before another binder with `be` left out, `… and $(b_n)$ a sequence with …`)
      | .w w :: .m _ :: .w a :: _ =>
        if w == w!"and" && (a == w!"a" || a == w!"an") then ((m :: acc).reverse, r)
        else if w == w!"and" then condsOf fresh f (r.drop 1) (m :: acc) else ((m :: acc).reverse, r)
      | .w w :: r' => if w == w!"and" then condsOf fresh f r' (m :: acc) else ((m :: acc).reverse, r)
      | _ => ((m :: acc).reverse, r)
    | none => (acc.reverse, cs)

/-- The vocabulary's type of maps between sets of elements of `dt` and of `ct`, with its
signature predicate (`$\\varphi\\colon G\\to H$` for structures). -/
def mapType (dt ct : Ty) : M (Option (Ty × Tm)) := do
  let st ← get
  let ms := st.vocab.methods.filter (·.op == .sig)
  pure <| ms.findSome? fun m =>
    match (st.vocab.const? m.const : Option Ty) with
    | some (Ty.fn (Ty.fn d Ty.prop) (Ty.fn (Ty.fn c Ty.prop) (Ty.fn t Ty.prop))) =>
      if d == dt && c == ct && t == m.ty then some (m.ty, Tm.const m.const) else none
    | _ => none

/-- Whether `t` is a type that one constructor of the vocabulary builds from the two types of a
signature `dt → ct`, in this order, both types that the article binds (`C ⥤ D` of a functor
`$F\colon C\to D$`, `Leanify.Types.UFunctorOf C D`): a noun of that sort binds the variable of
the signature as an object of the sort, not as a map (`headOf`). -/
def builtOnSig (t dt ct : Ty) : Bool :=
  -- (a type of the article, or a category of the vocabulary that it names, `Elab.ensureCategory`)
  let isType (u : Ty) : Bool := u.bound || match u with | .tcon _ => true | _ => false
  match t with
  | .tapp (.tapp (.tcon _) a) b => a == dt && b == ct && isType dt && isType ct
  | _ => false

/-- The predicate of a map of such a type bound by a signature with the domain and codomain
predicates `dp`, `cp` (of the scope outside the binder): stated where the variable is bound. -/
def mapSigPred (mt dt ct : Ty) (c : Tm) (dp cp : Option Tm) : Tm :=
  let d := (dp.map (shift 2 0)).getD (.lam dt .tt .tt)
  let k := (cp.map (shift 2 0)).getD (.lam ct .tt .tt)
  Tm.lam mt .tt (.app (.app (.app c d) k) (.loc 0))

/-- A map bound by a signature on a set of elements of a vocabulary's type that has numbers
in it (`$\\varphi\\colon G\\to H$`): its value at a number is its value at that element of
the domain (`\\varphi(1)` at the identity of `G`). Stated where the map is bound. -/
def numeralsIn (dt ct : Ty) (dp : Option Tm) : M (List Tm) := do
  let some p := dp | return []
  let st ← get
  let some m := st.vocab.methods.find? (fun m => m.ty == dt && m.op == .ofRealIn) | return []
  let some o := st.vocab.methods.find? (fun m => m.ty == dt && m.op == .ofReal) | return []
  let cty : Ty := .fn dt ct
  -- `fun f => ∀ r, f (ofReal r) = f (ofRealIn D r)`
  let body := Tm.eq (.app (.loc 1) (.app (.const o.const) (.loc 0)))
    (.app (.loc 1) (.app (.app (.const m.const) (shift 3 0 p)) (.loc 0)))
  pure [Tm.lam cty .tt (.all .real body)]

/-- The complement of a noun phrase, `$G$` of `subgroup $H$ of $G$`: the formula after the
first `of` that follows the noun's words. -/
def complementOf (np : List Chunk) : Option (List MTok) :=
  let rec go : List Chunk → Option (List MTok)
    | .w w :: rest =>
      match rest with
      | .m ts :: _ => if w == w!"of" then some ts else go rest
      | _ => go rest
    | .m _ :: rest => go rest
    | .p 45 :: rest => go rest
    | _ => none
  match np with
  | .w _ :: _ => go np
  | _ => none

/-- A standard property of a real function `t` on the domain `dom` (a predicate of real
numbers): `increasing` (Mathlib `MonotoneOn`), `strictly increasing`, `decreasing`,
`monotone`, `bounded`, `positive`, `nonnegative`, `negative`, `continuous`, `convex`,
`concave`, `differentiable`, `Lipschitz`, `injective`, …; `none` for other words. -/
def fnAdjectiveOn (t : Tm) (a : List Codes) (dom : Tm) : Option Tm :=
  let on (p : Prim) : Tm := .app (.app (.prim p) t) dom
  let terms (p : Tm → Tm) : Tm := .all .real (.imp (.app (shift 1 0 dom) (.loc 0)) (p (.app (shift 1 0 t) (.loc 0))))
  let a := a.map Grammar.lower
  -- (`non-decreasing`)
  let a := match a with
    | [n, w] => if n == w!"non" then [n ++ w] else a
    | _ => a
  if a == [w!"increasing"] || a == [w!"nondecreasing"] then some (on (.fnProp .monotone))
  else if a == [w!"decreasing"] || a == [w!"nonincreasing"] then some (on (.fnProp .antitone))
  else if a == [w!"strictly", w!"increasing"] then some (on .strictMonoOn)
  else if a == [w!"strictly", w!"decreasing"] then some (on (.fnProp .strictAnti))
  else if a == [w!"monotone"] then some (.or (on (.fnProp .monotone)) (on (.fnProp .antitone)))
  else if a == [w!"strictly", w!"monotone"] then some (.or (on .strictMonoOn) (on (.fnProp .strictAnti)))
  else if a == [w!"bounded"] then some (on (.fnProp .bounded))
  else if a == [w!"positive"] then some (on (.fnProp .pos))
  else if a == [w!"nonnegative"] then some (on (.fnProp .nonneg))
  else if a == [w!"negative"] then some (terms fun x => .lt x (.num 0))
  else if a == [w!"nonpositive"] then some (terms fun x => .le x (.num 0))
  else if a == [w!"continuous"] then some (on .continuousOn)
  else if a == [w!"concave"] then some (on .concaveOn)
  else if a == [w!"convex"] then some (on (.fnProp .convex))
  else if a == [w!"strictly", w!"convex"] then some (on (.fnProp .strictConvex))
  else if a == [w!"strictly", w!"concave"] then some (on (.fnProp .strictConcave))
  else if a == [w!"differentiable"] then some (on (.fnProp .differentiable))
  else if a == [w!"continuously", w!"differentiable"] then some (on (.fnProp .contDiff))
  else if a == [w!"injective"] || a == [w!"one-to-one"] then some (on (.fnProp .injective))
  else if a == [w!"lipschitz"] || a == [w!"lipschitz", w!"continuous"] then some (on (.fnProp .lipschitz))
  else if a == [w!"lower", w!"semicontinuous"] then some (on (.fnProp .lowerSemicont))
  else if a == [w!"upper", w!"semicontinuous"] then some (on (.fnProp .upperSemicont))
  -- (`uniformly continuous`: for every `ε>0` a `δ>0` with `|f(x)-f(y)|<ε` at points of the
  -- domain closer than `δ`; scope inside: `y`, `x`, `δ`, `ε`)
  else if a == [w!"uniformly", w!"continuous"] then
    let d (x : Tm) : Tm := .app (shift 4 0 dom) x
    let f (x : Tm) : Tm := .app (shift 4 0 t) x
    some (.all .real (.imp (.lt (.num 0) (.loc 0)) (.ex .real (.and (.lt (.num 0) (.loc 0))
      (.all .real (.all .real (.imp (.and (d (.loc 1)) (.and (d (.loc 0)) (.lt (.abs (.sub (.loc 1) (.loc 0))) (.loc 2))))
        (.lt (.abs (.sub (f (.loc 1)) (f (.loc 0)))) (.loc 3)))))))))
  -- (`constant`: the same value at any two points of the domain)
  else if a == [w!"constant"] then
    some (.all .real (.all .real (.imp (.and (.app (shift 2 0 dom) (.loc 1)) (.app (shift 2 0 dom) (.loc 0)))
      (.eq (.app (shift 2 0 t) (.loc 1)) (.app (shift 2 0 t) (.loc 0))))))
  else none

/-- `surjective` (`onto`) and `bijective` of a real function with a signature
`f\colon X\to Y` (domain `dom`, codomain `cod`, predicates of real numbers): every point of `Y`
is the value at a point of `X`; bijective, and injective on `X`. -/
def fnOnto (t : Tm) (a : List Codes) (dom cod : Tm) : Option Tm :=
  let a := a.map Grammar.lower
  let onto := Tm.all .real (.imp (.app (shift 1 0 cod) (.loc 0))
    (.ex .real (.and (.app (shift 2 0 dom) (.loc 0)) (.eq (.app (shift 2 0 t) (.loc 0)) (.loc 1)))))
  if a == [w!"surjective"] || a == [w!"onto"] then some onto
  else if a == [w!"bijective"] then some (.and (.app (.app (.prim (.fnProp .injective)) t) dom) onto)
  else none

/-- `fnAdjectiveOn`, and `nonX` (`non-constant`, `nonconstant`): not `X`, for the words
that it reads other than `positive`, `negative`, `increasing` and `decreasing` (whose `non`
words it reads itself). -/
def fnAdjectiveOnNeg (t : Tm) (a : List Codes) (dom : Tm) : Option Tm :=
  match fnAdjectiveOn t a dom with
  | some p => some p
  | none =>
    match a.map Grammar.lower with
    | [w] =>
      let x := w.drop 3
      if w.take 3 != w!"non" || [w!"positive", w!"negative", w!"increasing", w!"decreasing"].contains x then none
      else (fnAdjectiveOn t [x] dom).map Tm.not
    | _ => none

/-- A property of a sequence `t` of real numbers (a real function whose terms are its values
at the natural numbers), said of its terms: `increasing` (Mathlib `Monotone`), `strictly
increasing` (`StrictMono`), `decreasing`, `monotone`, `bounded`, `positive`, … -/
def seqAdjective (t : Tm) (a : List Codes) : Option Tm :=
  let a' := a.map Grammar.lower
  -- (of its terms only: not the properties of a function of the line)
  if [[w!"continuous"], [w!"convex"], [w!"concave"], [w!"differentiable"], [w!"continuously", w!"differentiable"],
      [w!"strictly", w!"convex"], [w!"strictly", w!"concave"], [w!"lower", w!"semicontinuous"],
      [w!"upper", w!"semicontinuous"]].contains a' then none
  else fnAdjectiveOn t a (.lam .real .tt (.app (.prim .isNat) (.loc 0)))

/-- `of the form $E$` at the start of the chunks: the formula, and the chunks after it. -/
def ofFormOf (cs : List Chunk) : Option (MT × List Chunk) := match cs with
  | .w o :: .w t :: .w fm :: .m ts :: rest =>
    if o != w!"of" || t != w!"the" || fm != w!"form" then none else
    (Math.parseFormula ts).map (·, rest)
  | _ => none

/-- `of the form $E$` (`primes of the form $4k+3$`, `of the form $2^n-1$`): the number `obj`
(bound first in `sc`) is the value of `E` for some values of its letters that nothing else
binds, integers, or natural numbers where they stand in an exponent. -/
def ofFormBody (sc : Scope) (obj : Codes) (e : MT) : M Tm := do
  let rec lets : Nat → Bool → MT → List (Codes × Bool)
    | 0, _, _ => []
    | k + 1, ex, m => match m with
      | .id n => [(n, ex)]
      | .add a b | .minus a b | .mul a b | .div a b | .frac a b => lets k ex a ++ lets k ex b
      | .sup b x => lets k ex b ++ lets k true x
      | .neg a | .abs a => lets k ex a
      | .app _ as => as.flatMap (lets k ex)
      | _ => []
  let letter (n : Codes) : Bool := match n with
    | [ch] => (97 ≤ ch && ch ≤ 122) || (65 ≤ ch && ch ≤ 90)
    | _ => false
  let cand := (lets 32 false e).filter fun (n, _) => letter n && (Elab.lookupLocal sc n).isNone
  let free ← cand.filterM fun (n, _) => do pure (← Elab.lookupGlob n).isNone
  let names := (free.map (·.1)).eraseDups
  if names.isEmpty then fail E.unsupported
  let natural (n : Codes) : Bool := free.any fun (m, ex) => m == n && ex
  let body := names.foldr (fun n acc =>
    MT.quant false [n] (.id (if natural n then w!"\\mathbb{N}" else w!"\\mathbb{Z}")) acc)
    (MT.chain (.id obj) [(.eq, e)])
  let (p, pty) ← Elab.term 100000 sc none body
  if pty != .prop then fail E.type
  pure p

/-- The words `cs` begin an entry of the vocabulary that is written for types with a class
(`open`, of a subset of a topological space; `continuous`, of a map between two) and is not
read here because a type of the article was bound without that class: the finding that
says so. `subj` is the type of the object that the words are said of, where it is known;
else `tys` are the types that the phrase names. Nothing happens if there is no such entry. -/
def lacksClass (cs : List Chunk) (subj : Option Ty) (tys : List Nat) : M Unit := do
  let st ← get
  let V := st.vocab
  let cs := (kw [w!"a"] cs <|> kw [w!"an"] cs <|> kw [w!"the"] cs).getD cs
  let starts (p : Phrase) : Bool :=
    match Notation.startsApart p cs with
    | true => false
    | false => if Notation.hasSlots p then (Notation.matchPrefixGo p cs []).isSome else (matchPhraseGo p cs).isSome
  -- (the entries that begin here, from one walk through them: this is asked at every phrase that
  -- is not read, also where another reading of the sentence is then found)
  let entries : List (Ty × Tm × Phrase) :=
    (modsAt V.generic cs).filterMap (fun m => match starts m.phrase with
      | true => some (m.ty, m.pred, m.phrase) | false => none) ++
    (nounsAt V.generic cs).flatMap (fun n =>
      (match starts n.sing with | true => [(n.ty, n.pred, n.sing)] | false => []) ++
      (match starts n.plural with | true => [(n.ty, n.pred, n.plural)] | false => []))
  let classes := st.tyVars.map fun (e : Codes × List Ty) => e.2
  -- (a word that is also said of maps between two modules over one ring, a third type)
  let overSame : Bool := entries.any fun (_, pred, _) => pred.anyTy (Ty.hasParAt 2)
  for (ty, pred, phrase) in entries do
    -- (a word about maps between two types, where no signature says between which)
    if subj.isNone && ty.hasParAt 1 then
      fail E.finding w!"a map between sets or structures of the article is bound with its signature: write $f\\colon X\\to Y$, or `a map $f$ from $X$ to $Y$`"
    -- (the types at which the entry would be read)
    let insts : List (List Ty) := match subj with
      | some t => match Ty.parsAt ty t [] with
        | some acc => [[(acc.lookup 0).getD (.par 0), (acc.lookup 1).getD (.par 1)]]
        | none => []
      | none => tys.map fun k => [Ty.tvar k]
    for ts in insts do
      let p := pred.instPars ts
      if !(p.anyTy Ty.hasPar) then
        let have_ := ts.flatMap (V.classesAt classes)
        -- (and those that the type of the entry needs, `a measure on $X$`)
        if let some c := ((V.needsOf p ++ V.tyNeedsMissing ts (V.givesClass have_) (ty.instPars ts)).filter
            fun c => !V.givesClass have_ c).head? then
          if let some (k, args) := c.conApp then
            let cname := ((V.tycon? k).map (·.name)).getD w!"structure"
            let tname ← Elab.tyName (args.getLast?.getD (.par 0))
            -- (the words of the phrase; of `$v$-NAME`, the name)
            let ws := (phrase.filterMap fun i => match i with | .w w => some w | _ => none).dropWhile (· == w!"-")
            let onProduct ← Elab.isProductType (args.getLast?.getD (.par 0))
            fail E.finding (quoted ws ++ w!" needs the structure `" ++ cname ++ w!"` on " ++ tname ++ w!", and " ++ tname ++
              (if onProduct then w!" was bound without it: " ++ Elab.productPlain
               else w!" was bound without it: bind it with that structure, or say in which structure that the article names it is meant") ++
              (if overSame then w!" (of modules and vector spaces, it is said of a map between two over the same ring or field)" else []))

/-- What a predicate of a type says of it: the classes that it asks (`fun G : kind 0 => inst
(Group (par 0))`), and what else it says (a notion of types that the article defines, at the
type); `none` if it is no such predicate. -/
def kindParts (p : Tm) : Option (List Ty × List Tm) :=
  match p with
  | .lam (.kind _) .tt body =>
    some (body.conjuncts.filterMap (fun c => match c with | .inst t => some t | _ => none),
      body.conjuncts.filter fun c => match c with | .inst _ | .tt => false | _ => true)
  | _ => none

/-- Match the formula `p` of the subject of a notion, in which the variables `vs` are
unknowns, with the formula `t` of an object: the values of the unknowns that make the two the
same formula (`n` is `9` where `\mathbb{R}^n\to\mathbb{R}^n` meets
`\mathbb{R}^9\to\mathbb{R}^9`). The names of the maps of two signatures do not matter. -/
def mtMatch (vs : List Codes) : Nat → MT → MT → List (Codes × MT) → Option (List (Codes × MT))
  | 0, _, _, _ => none
  | f + 1, p, t, acc =>
    let many (ps ts : List MT) : Option (List (Codes × MT)) :=
      if ps.length != ts.length then none
      else (ps.zip ts).foldlM (fun a (pq : MT × MT) => mtMatch vs f pq.1 pq.2 a) acc
    match p, t with
    | .id n, _ =>
      if vs.contains n then
        match acc.lookup n with
        | some u => (mtMatch [] f u t []).map fun _ => acc
        | none => some (acc ++ [(n, t)])
      else match t with
        | .id m => if n == m then some acc else none
        | _ => none
    | .num a, .num b => if a == b then some acc else none
    | .sub a b, .sub a' b' => many [a, b] [a', b']
    | .sup a b, .sup a' b' => many [a, b] [a', b']
    | .add a b, .add a' b' => many [a, b] [a', b']
    | .minus a b, .minus a' b' => many [a, b] [a', b']
    | .mul a b, .mul a' b' => many [a, b] [a', b']
    | .div a b, .div a' b' => many [a, b] [a', b']
    | .frac a b, .frac a' b' => many [a, b] [a', b']
    | .interval a b, .interval a' b' => many [a, b] [a', b']
    | .hat a, .hat a' => many [a] [a']
    | .neg a, .neg a' => many [a] [a']
    | .abs a, .abs a' => many [a] [a']
    | .app g as, .app g' as' => many (g :: as) (g' :: as')
    | .tuple xs, .tuple xs' => many xs xs'
    | .ival a b l r, .ival a' b' l' r' => if l == l' && r == r' then many [a, b] [a', b'] else none
    | .sig _ d c, .sig _ d' c' => many [d, c] [d', c']
    | _, _ => none

/-- A formula of a shape, for findings: its letters, numbers, powers and indices. -/
def mtShort : Nat → MT → Codes
  | 0, _ => w!"\\ldots"
  | f + 1, m => match m with
    | .id n => n
    | .num k => (Nat.toDigits 10 k).map Char.toNat
    | .sup b e => mtShort f b ++ w!"^{" ++ mtShort f e ++ w!"}"
    | .sub b e => mtShort f b ++ w!"_{" ++ mtShort f e ++ w!"}"
    | .sig _ d c => mtShort f d ++ w!"\\to " ++ mtShort f c
    | _ => w!"\\ldots"

/-- The shape of the object `k` of the scope, as `notionShapes` has the shapes of the subjects
of notions: the signature with which the map `k` was bound in this result, or the complement
of the noun it was bound with (`a subset $B$ of $Y$`). -/
def objShape (k : Codes) : M (Option MT) := do
  let st ← get
  let here (e : Nat) : Bool := e == st.curEnv || st.curProved == some e
  if let some (_, _, d, c) := st.objSigs.find? fun (e, g, _, _) => g == k && here e then
    return some (.sig (.id k) d c)
  if let some (_, _, d, c) := st.sigDoms.find? fun (e, g, _, _) => g == k && here e then
    return some (.sig (.id k) d c)
  match st.complements.find? fun ((e, n, _) : Nat × Codes × List MTok) => n == k && here e with
  | some (_, _, ts) => pure (Math.parseFormula ts)
  | none => pure none

/-- The shape of the object of a noun phrase (`objShape`), from its words: its signature (`a
map $g\colon\mathbb{R}^9\to\mathbb{R}^9$`), or the complement after its letter (`a subset $B$
of $Y$`). -/
def chunksShape (cs : List Chunk) : Option MT :=
  (cs.findSome? fun c => match c with
    | .m ts => match Math.parseSig ts with
      | some (.sig n d c) => some (MT.sig n d c)
      | _ => none
    | _ => none) <|>
  (match cs.dropWhile (fun c => match c with | .w _ => true | _ => false) with
    | .m [.id _] :: .w p :: .m ts :: _ =>
      if [w!"of", w!"in", w!"on", w!"over"].contains p then Math.parseFormula ts else none
    | _ => none)

/-- A notion of the article said of an object of another type than the subject of its
definition. Where the notion has a shape (`notionShapes`), the finding says so, and of a map
of `k` real variables (`g\colon\mathbb{R}^3\to\mathbb{R}^3`, `domainsOf`) what its type is; it
stays a type mismatch, as the others are. -/
def notionTypeMismatch {α : Type} (i : Nat) (name : List Codes) (ty : Ty) : M α := do
  let some s := (← get).notionShapes.lookup i | fail E.type
  let coords : Bool := match ty with
    | .fn .real (.fn .real _) => true
    | _ => false
  fail E.type (quoted name ++ w!" is a notion of the objects of its definition ($" ++ mtShort 6 s ++
    w!"$), and it is said here of " ++ (← Elab.kindName ty) ++ w!" of another type" ++
    (if coords then w!" (a map of $\\mathbb{R}^k$ with $2\\le k\\le8$ is a function of $k$ real variables; for a map of vectors, write the dimension as a letter: Let $m=3$, then $g\\colon\\mathbb{R}^m\\to\\mathbb{R}^m$)" else []))

/-- The variables of a result that a notion defined in it takes as parameters: the definition
`i` at the values that the shape of the object gives them (`obj`, matched with the shape of
the subject of the definition, `notionShapes`), and else at the variables of these names in
force where the word is used. A finding where one of them is neither: the notion says
something of its object only with them. -/
def notionParams (sc : Scope) (i : Nat) (name : List Codes) (obj : Option MT := none) : M (List (Tm × Ty)) := do
  let st ← get
  let ns := (st.implicits.lookup i).getD []
  if ns.isEmpty then return []
  -- (the types of the parameters: the first arguments of the definition)
  let rec argTys : Nat → Ty → List Ty
    | 0, _ => []
    | k + 1, .fn a b => a :: argTys k b
    | _ + 1, _ => []
  let tys := argTys ns.length (((st.globs[i]?).map (·.ty)).getD .prop)
  -- (the values that the shape of the object gives them: `n` is `9` for a map
  -- `\mathbb{R}^9\to\mathbb{R}^9` where the notion is one of maps `\mathbb{R}^n\to\mathbb{R}^n`)
  let shape := st.notionShapes.lookup i
  let σ : List (Codes × MT) := match shape, obj with
    | some p, some o => (mtMatch ns 64 p o []).getD []
    | _, _ => []
  let said := quoted name
  -- (a shape of another form: no values of the variables make it the subject's)
  if let (some p, some o, []) := (shape, obj, σ) then
    if ns.any fun n => (lookupLocal sc n).isNone then
      fail E.finding (said ++ w!" is defined for the objects $" ++ mtShort 6 p ++ w!"$ with $" ++ ((ns.intersperse w!"$, $").flatten) ++
        w!"$ of the result of its definition, and it is said here of an object $" ++ mtShort 6 o ++
        w!"$, which no value of " ++ (if ns.length == 1 then w!"it" else w!"them") ++ w!" makes of that form")
  let objSays : Codes := match shape, obj with
    | some _, some _ => w!", and the object it is said of does not give it"
    | some _, none => w!", and the object it is said of is not bound with a signature or a complement that gives it"
    | none, _ => []
  (ns.zip tys).mapM fun (n, ty) => do
    match σ.lookup n with
    | some m =>
      let kn ← Elab.kindName ty
      let (t, ty') ← tryCatch (Elab.term 100000 sc none m) fun _ =>
        fail E.finding (said ++ w!" is defined with $" ++ n ++ w!"$ of the result of its definition, and the object it is said of has $" ++
          mtShort 6 m ++ w!"$ in its place, which is not read as " ++ kn)
      if ty' != ty then
        fail E.finding (said ++ w!" is defined with $" ++ n ++ w!"$ of the result of its definition, and the object it is said of has $" ++
          mtShort 6 m ++ w!"$ in its place: " ++ (← Elab.kindName ty') ++ w!" where " ++ (← Elab.kindName ty) ++ w!" is expected")
      pure (t, ty)
    | none =>
      match lookupLocal sc n with
      | some (j, t) => pure (.loc j, t)
      | none =>
        fail E.finding (said ++ w!" is defined with $" ++ ((ns.intersperse w!"$, $").flatten) ++
          w!"$ of the result of its definition, and is said of an object with the " ++
          (if ns.length == 1 then w!"variable" else w!"variables") ++ w!" of that name in force: $" ++ n ++
          w!"$ is not bound here (Let $" ++ n ++ w!"$ be …)" ++ objSays)

/-- Whether the variable at the index `k` of its scope occurs in the term. -/
def occursLoc (k : Nat) (t : Tm) : Bool := shift 1 k (Tm.subst .tt k t) != t

/-- The variables of a result that the notion defined in it names, among `env` (outermost
first; in the term `t`, the last of them is at the index `0`): those that occur in `t`, and
those that the binders of such variables name. The types are no such variables. -/
def notionUses (env : List BindInfo) (t : Tm) : List Bool :=
  let n := env.length
  let isVar (j : Nat) : Bool := match (env[j]? : Option BindInfo) with
    | some b => (match b.ty with | .kind _ => false | _ => true)
    | none => false
  let direct : List Bool := (List.range n).map fun j => isVar j && occursLoc (n - 1 - j) t
  -- (from the last to the first: a binder names earlier variables only; in the predicate of
  -- the variable `j`, the variable `i < j` is at the index `j - i`)
  (List.range n).reverse.foldl (fun (used : List Bool) j =>
    if !(used.getD j false) then used else
    match ((env[j]? : Option BindInfo).bind fun b => b.pred) with
    | none => used
    | some q => (List.range n).map fun i => used.getD i false || (i < j && isVar i && occursLoc (j - i) q)) direct

/-- What the binder of a type asks of it beyond its structures (`a finite group $G$`: that
`G` is finite). The structures are those of every statement about the type, and a definition
finds the ones it needs in the constants it uses; a property of the type (a class that is
one, `Finite`, `CompactSpace`) is a hypothesis of the sentence, which no constant names. It
is a term of the scope with the type pushed, as the predicate is (what it says of other
variables of the result, `the domain of the set $A$`, is said of them there). -/
def kindExtra (b : BindInfo) : M Tm := do
  let .kind n := b.ty | pure .tt
  let regs ← Elab.classesOf n
  let V := (← get).vocab
  let property (c : Ty) : Bool := match c.conApp with
    | some (k, _) => ((V.tycon? k).map (·.prop)).getD false
    | none => false
  let asked : List Tm := match b.pred with
    | some (.lam (.kind _) .tt body) => body.conjuncts.map (Tm.subst .tt 0)
    | _ => []
  pure (Elab.conjAll (asked.filter fun c => match c with
    | .inst c => !regs.contains c || property c
    | .tt => false
    | _ => true))

/-- Whether a modifier of types is not said of a type with the structures `have_`
(`Modifier.notOf`). -/
def kindModBarred (V : Vocab) (have_ : List Ty) (m : Modifier) : Bool :=
  m.notOf.any fun cs => cs.all fun c => have_.any fun h => match h.conApp with
    | some (k, _) => Bits.has (V.classBits k) c
    | none => false

/-- Whether the structures `have_` of the type `t` (with the scalars `scalars` of its classes
over another type) give what a modifier of types asks for: the structures that its classes
need, and those of the statement it makes. -/
def kindModGiven (V : Vocab) (have_ : List Ty) (t : Ty) (scalars : List Ty) (m : Modifier) : Bool :=
  match kindParts m.pred with
  | none => false
  | some (cls, others) =>
    let at_ := cls.map (Ty.instPars ([t] ++ scalars.take 1))
    (at_.all fun a => match a.conApp with
      | some (c, args) => (((V.tycon? c).map (·.needs)).getD []).all fun need =>
          V.givesClass have_ (V.needAt need args t scalars)
      | none => true) &&
    (others.all fun o => (V.needsOf (o.instPars ([t] ++ scalars.take 1))).all (V.givesClass have_))

/-- Whether a modifier of types is said of a type with these structures: they give what it asks
for (`kindModGiven`), and it is not one of which the modifier does not say this
(`Modifier.notOf`). An adjective with several meanings (`simple` of a group and of a ring,
`nilpotent` of a group and of a Lie algebra) is the one that fits. -/
def kindModFits (V : Vocab) (have_ : List Ty) (t : Ty) (scalars : List Ty) (m : Modifier) : Bool :=
  kindModGiven V have_ t scalars m && !kindModBarred V have_ m

/-- The finding for an adjective of types none of whose meanings is said of a type with these
structures, where one is about a part of them only (the addition of a module, the set of its
elements). It names the phrases that say which meaning is meant (`finite as a set`). `none`:
no such adjective. -/
def kindModOpen? (V : Vocab) (have_ : List Ty) (t : Ty) (scalars : List Ty) (cands : List Modifier) (phrase : Phrase) : Option Codes :=
  if !(cands.any fun m => kindModBarred V have_ m && kindModGiven V have_ t scalars m) then none else
  let rec join : List Codes → Codes
    | a :: h :: b :: rest => if h == w!"-" then a ++ h ++ join (b :: rest) else a ++ [32] ++ join (h :: b :: rest)
    | [a, b] => a ++ [32] ++ b
    | [a] => a
    | [] => []
  let words (p : Phrase) : Codes := join (p.filterMap fun i => match i with | .w w => some w | _ => none)
  let asked := phrase ++ [PItem.w w!"as"]
  let more := ((kindModsAt V.generic (phrase.filterMap fun i => match i with | .w w => some (Chunk.w w) | _ => none)).filter fun m =>
    m.phrase.take asked.length == asked && kindModFits V have_ t scalars m).map fun m => w!"`" ++ words m.phrase ++ w!"`"
  some (w!"\"" ++ words phrase ++ w!"\" has no clear meaning here: the vocabulary has it of another kind of object, or of a part of the structure only (the set of the elements, the addition, the multiplication)" ++
    (if more.isEmpty then w!". Say in other words what is meant" else
      w!". Say which is meant: " ++ (more.intersperse w!" or ").flatten))

/-- A noun phrase whose noun is a noun of types (`a group $G$`, `compact Hausdorff space
$X$`): the variable is a type that the article binds, with the classes of the noun and its
modifiers. Of two classes of which one gives the other, the one that gives it is kept (an
abelian group has one multiplication, that of `CommGroup`); two classes that give the same
class and are not such a pair would be two structures of that class on the type, and are
refused. `none`: not such a phrase. -/
def kindPhrase? (np : List Chunk) (anon : Bool := false) (outer : Scope := []) : M (Option BindInfo) := do
  let V := (← get).vocab
  let G := V.generic
  if G.kinds.isEmpty then return none
  -- (the words before the other type of a noun: `over`)
  let preps : List Codes := G.kindPreps
  -- (`a given group`, `an arbitrary ring`: the words say how the type is chosen, not what it is)
  let np := match np with
    | .w w :: c :: rest =>
      if (w == w!"arbitrary" || w == w!"given" || w == w!"fixed") && (match c with | .w _ => true | _ => false) then c :: rest else np
    | _ => np
  -- (`a monoid $M$ with zero`, the binder of `Let $M$ be a monoid with zero`: where the words
  -- with those after the variable are a noun of types, the variable is after them)
  let np := match np.findIdx? (fun c => match c with | .m _ => true | _ => false) with
    | some i =>
      let tail := np.drop (i + 1)
      -- (`an act $X$ with zero over $M$`: the other type of the noun comes after its words)
      let overTail : List Chunk := match tail.reverse with
        | .m [.id k] :: .w p :: _ =>
          if preps.contains p then [.w p, .m [.id k]] else []
        | _ => []
      let tail := tail.take (tail.length - overTail.length)
      let moved := np.take i ++ tail
      let isNoun : Bool := (match tail with | .w w :: _ => w == w!"with" | _ => false) &&
        (tail.all fun c => match c with | .w _ => true | _ => false) &&
        G.kinds.any fun n => [n.sing, n.plural].any fun ph =>
          ph.any (fun it => match it with | .w w => w == w!"with" | _ => false) &&
          (List.range (i + 1)).any fun j => (match matchPhrase ph (moved.drop j) with | some (none, []) => true | _ => false)
      if isNoun then moved ++ (np.drop i).take 1 ++ overTail else np
    | none => np
  -- a noun of types over another type of the article (`a vector space $V$ over $K$`, `a
  -- $K$-vector space $V$`, `an $R$-module $M$`): the letter of the other type, apart
  let st0 ← get
  let isTyName (k : Codes) : Bool := match Elab.lookupLocal outer k with
    | some (_, .kind _) => true
    | _ => (st0.envBinders ++ st0.fixed.map (·.2)).any fun b =>
        b.name == k && (match b.ty with | .kind _ => true | _ => false)
  -- (a second noun of types over another type of the article, `a module $M$ over $R$ and a
  -- Lie ring module over $L$`: the type has the classes of both nouns, each over its own
  -- other type. The words between `and a` and the preposition are a noun over another type,
  -- with its adjectives; otherwise the phrase is read as before.)
  let second? : Option (List Chunk × List Modifier × Noun × Codes) :=
    let wordsOnly (ph : Phrase) : Bool := ph.all fun i => match i with | .w _ => true | _ => false
    let rec noun2 : Nat → List Chunk → List Modifier → Option (List Modifier × Noun)
      | 0, _, _ => none
      | f + 1, cs, acc =>
        match (kindsAt G cs).find? fun n => n.arg.isSome && wordsOnly n.sing &&
            (match matchPhrase n.sing cs with | some (none, []) => true | _ => false) with
        | some n => some (acc, n)
        | none =>
          let cands := (kindModsAt G cs).filterMap fun m => if !m.prenominal || !wordsOnly m.phrase then none else
            match matchPhrase m.phrase cs with
            | some (none, r) => some (m, r)
            | _ => none
          match cands.foldl (fun (best : Option (Modifier × List Chunk)) c => match best with
              | some b => if c.1.phrase.length > b.1.phrase.length then some c else best
              | none => some c) none with
          | some (m, r) => noun2 f r (acc ++ [m])
          | none => none
    (List.range np.length).findSome? fun i =>
      match (np[i]? : Option Chunk), (np[i + 1]? : Option Chunk) with
      | some (Chunk.w a), some (Chunk.w d) =>
        if i == 0 || a != w!"and" || !(d == w!"a" || d == w!"an") then none else
        let rest := np.drop (i + 2)
        (List.range rest.length).findSome? fun j =>
          match (rest[j]? : Option Chunk), (rest[j + 1]? : Option Chunk) with
          | some (Chunk.w p), some (Chunk.m [.id k]) =>
            if j == 0 || !preps.contains p then none else
            let tail := rest.drop (j + 2)
            if !(match tail with | [] | [.m _] => true | _ => false) then none else
            (noun2 8 (rest.take j) []).bind fun (ms, n) =>
              if ((n.arg.map (·.1)).getD []).contains p then some (np.take i ++ tail, ms, n, k) else none
          | _, _ => none
      | _, _ => none
  let np := match second? with
    | some (np', _) => np'
    | none => np
  let (np, over) : List Chunk × Option Codes := match np with
    | .m [.id k] :: .p 45 :: rest => (rest, some k)
    | _ =>
      match (List.range np.length).find? fun i => i > 0 && (match (np[i]? : Option Chunk), (np[i + 1]? : Option Chunk) with
          | some (Chunk.w p), some (Chunk.m [.id _]) => preps.contains p
          -- (a Greek letter that the article has bound as a type: `over $\Gamma$`)
          | some (Chunk.w p), some (Chunk.m [.cmd c]) => preps.contains p && isTyName ([92] ++ c)
          | _, _ => false) with
      | some i => match np[i + 1]? with
        | some (.m [.id k]) => (np.take i ++ np.drop (i + 2), some k)
        | some (.m [.cmd c]) => (np.take i ++ np.drop (i + 2), some ([92] ++ c))
        | _ => (np, none)
      | none => (np, none)
  -- (a second type over which the type is the same kind of object, `a module $M$ over $A$ and
  -- over $R$`: its classes over the one type are said over the other as well)
  let (np, over2) : List Chunk × Option Codes := if over.isNone then (np, none) else
    match (List.range np.length).find? fun i => i > 0 && (match (np[i]? : Option Chunk), (np[i + 1]? : Option Chunk), (np[i + 2]? : Option Chunk) with
        | some (Chunk.w a), some (Chunk.m [.id _]), _ => preps.contains a
        | _, _, _ => false) with
    | some i => match np[i + 1]? with
      | some (.m [.id k]) => (np.take i ++ np.drop (i + 2), some k)
      | _ => (np, none)
    | none => (np, none)
  -- (`every boolean ring`, with `anon`: a type without a letter)
  let np := if anon && !(np.any fun c => match c with | .m _ | .d _ _ => true | _ => false) then
    np ++ [.m [.id w!"\\everytype"]] else np
  -- (a word that the article defines is the article's, before one of the vocabulary)
  let own {α : Type} (field : α → Codes) (xs : List α) : List α :=
    xs.filter (field · == w!"this article") ++ xs.filter (field · != w!"this article")
  let kindsAt (cs : List Chunk) : List Noun := own (·.field) (kindsAt G cs)
  let kindModsAt (cs : List Chunk) : List Modifier := own (·.field) (kindModsAt G cs)
  -- (words, and a formula that is a part of the name: `$C^*$-algebra`)
  let noSlot (ph : Phrase) : Bool := ph.all fun i => match i with | .w _ | .m _ => true | _ => false
  -- the modifiers after the noun, to the end of the phrase (or to its variable)
  -- (a modifier with a number, `of order $n$`: the formula of the number with it)
  let rec post : Nat → List Chunk → List (Modifier × Option (List MTok)) → Option (List (Modifier × Option (List MTok)) × List Chunk)
    | 0, cs, acc => some (acc, cs)
    | f + 1, cs, acc =>
      match cs with
      | [] | [.m _] => some (acc, cs)
      | _ =>
        match (kindModsAt cs).findSome? fun m => if m.prenominal then none else
            match matchPhrase m.phrase cs with
            | some (none, r) => if noSlot m.phrase then some (m, none, r) else none
            -- (a number, or a set of objects of another type: `nums` below)
            | some (some u, r) => (match (Notation.slotTys 1 m.pred).head? with
              | some Ty.real | some (.fn _ .prop) => some (m, some u, r)
              | _ => none)
            | none => none with
        | some (m, u, r) => post f r (acc ++ [(m, u)])
        | none => none
  -- the noun at the start of `cs`, with what follows it: the variable and modifiers
  let nounAt (cs : List Chunk) : Option (Noun × List MTok × List (Modifier × Option (List MTok))) :=
    let cands := (kindsAt cs).filterMap fun n =>
      [n.sing, n.plural].findSome? fun ph => if !noSlot ph then none else
        match matchPhrase ph cs with
        | some (none, .m v :: r) => (post 8 r []).bind fun (ms, r') => if r'.isEmpty then some (n, v, ms, ph.length) else none
        | some (none, r) => (post 8 r []).bind fun (ms, r') => match r' with
          | [.m v] => some (n, v, ms, ph.length)
          | _ => none
        | _ => none
    -- (with a type after `over`, a noun over another type: `a normed space $E$ over $K$`, of
    -- the words that also name a noun without one)
    let cands := if over.isSome && cands.any (·.1.arg.isSome) then cands.filter (·.1.arg.isSome) else
      if over.isNone && cands.any (·.1.arg.isNone) then cands.filter (·.1.arg.isNone) else cands
    -- (the noun with the most words: `topological space` before `space`)
    (cands.foldl (fun (best : Option (Noun × List MTok × List (Modifier × Option (List MTok)) × Nat)) c => match best with
      | some b => if c.2.2.2 > b.2.2.2 then some c else best
      | none => some c) none).map fun (n, v, ms, _) => (n, v, ms)
  -- (an adjective that the article defines, where a noun of the vocabulary begins with its
  -- words and the words after them are a noun: the article's word, `a boolean ring` after `We
  -- say that $R$ is boolean if …`, as a word that the article defines is the article's)
  let ownAdj (n : Noun) (cs : List Chunk) : Option (Modifier × List Chunk) :=
    if n.field == w!"this article" then none else
    (kindModsAt cs).findSome? fun m =>
      if m.field != w!"this article" || !m.prenominal || !noSlot m.phrase then none else
      let k := m.phrase.length
      if !(n.sing.take k == m.phrase || n.plural.take k == m.phrase) then none else
      match matchPhrase m.phrase cs with
      | some (none, r) => if (nounAt r).isSome then some (m, r) else none
      | _ => none
  let rec pre : Nat → List Chunk → List Modifier → Option (List Modifier × Noun × List MTok × List (Modifier × Option (List MTok)))
    | 0, _, _ => none
    | f + 1, cs, acc =>
      match nounAt cs with
      | some (n, v, ms) =>
        match ownAdj n cs with
        | some (m, r) => pre f r (acc ++ [m])
        | none => some (acc, n, v, ms)
      | none =>
        -- (the adjective with the most words: `finite-dimensional` before `finite`)
        let cands := (kindModsAt cs).filterMap fun m => if !m.prenominal || !noSlot m.phrase then none else
            match matchPhrase m.phrase cs with
            | some (none, r) => some (m, r)
            | _ => none
        match cands.foldl (fun (best : Option (Modifier × List Chunk)) c => match best with
            | some b => if c.1.phrase.length > b.1.phrase.length then some c else best
            | none => some c) none with
        | some (m, r) => pre f r (acc ++ [m])
        | none => none
  let some (pres, n, vts, posts) := pre 8 np [] | return none
  let some v := varName vts | return none
  -- (an adjective with several meanings: the one whose structures the noun gives)
  let nounCls : List Ty := ((kindParts n.pred).map (·.1)).getD []
  let pickOf (cls : List Ty) (m : Modifier) : M Modifier :=
    if kindModFits V cls (.par 0) [.par 1] m then pure m else
    let ms := own (·.field) G.kindMods |>.filter fun m' => m'.phrase == m.phrase && m'.prenominal == m.prenominal
    match ms.find? (kindModFits V cls (.par 0) [.par 1]) with
    | some m' => pure m'
    | none => match kindModOpen? V cls (.par 0) [.par 1] ms m.phrase with
      | some f => fail E.finding f
      | none => pure m
  let pick := pickOf nounCls
  let pres ← pres.mapM pick
  -- (the number of a modifier is read in the scope of the phrase: a number bound before)
  let mut nums : List Tm := []
  for (m, u) in posts do
    if let some u := u then
      let some mt := Math.parseFormula u | fail E.unsupported
      -- (a number; or, of a modifier about a set of objects of another type, that set:
      -- its objects are the other type, `par 1`)
      match m.pred with
      | .lam .real _ _ =>
        let a ← Elab.asReal (← Elab.term 100000 outer none mt)
        -- (the predicate of a binder is a term of the scope with its variable: one more)
        nums := nums ++ [Notation.betaApply m.pred [shift 1 0 a]]
      | _ =>
        -- (a set of the scope: a variable of the result is in it, since the binder comes
        -- after the variables that its phrase uses, `withoutSlotArgs`)
        let (a, aty) ← Elab.term 100000 outer none mt
        let .fn el .prop := aty | fail E.type
        -- (objects of the types of the article: a set of numbers is no such set)
        if !el.bound then fail E.type
        nums := nums ++ [(Notation.betaApply m.pred [shift 1 0 a]).instPars [.par 0, el]]
  let posts : List Modifier ← (posts.filter (·.2.isNone)).mapM fun x => pick x.1
  -- the other type: a type in force, of the scope or of the result (or the real numbers,
  -- which the noun names itself)
  let other : Option Ty ← match n.arg, over with
    | none, none => pure none
    | none, some _ => return none
    | some _, none =>
      fail E.finding (quoted (n.sing.filterMap fun i => match i with | .w w => some w | _ => none) ++
        w!" is over a ring or a field that the article binds: name it (… $" ++ v ++ w!"$ over $K$, after `Let $K$ be a field`)")
    | some _, some k => do
      let st ← get
      let found : Option Nat := match Elab.lookupLocal outer k with
        | some (_, .kind m) => some m
        | _ => (st.envBinders ++ st.fixed.map (·.2)).findSome? fun b =>
            if b.name == k then (match b.ty with | .kind m => some m | _ => none) else none
      match found with
      | some m => pure (some (Ty.tvar m))
      | none => fail E.finding (w!"$" ++ k ++ w!"$ is no ring or field that the article has bound: bind it first (Let $" ++ k ++ w!"$ be a field.)")
  let other2 : Option Ty ← match over2 with
    | none => pure none
    | some k => do
      let st ← get
      let found : Option Nat := match Elab.lookupLocal outer k with
        | some (_, .kind m) => some m
        | _ => (st.envBinders ++ st.fixed.map (·.2)).findSome? fun b =>
            if b.name == k then (match b.ty with | .kind m => some m | _ => none) else none
      match found with
      | some m => pure (some (Ty.tvar m))
      | none => fail E.finding (w!"$" ++ k ++ w!"$ is no ring or field that the article has bound: bind it first (Let $" ++ k ++ w!"$ be a field.)")
  let some said := ([n.pred] ++ (pres ++ posts).map (·.pred) ++ nums).mapM kindParts | fail E.unsupported
  let twoOthers : Bool := (said.flatMap (·.1)).any (Ty.hasParAt 2)
  let cls := ((said.flatMap (·.1)).eraseDups).flatMap fun c => match other with
    | some s =>
      let c1 := c.instPars [.par 0, s]
      match other2 with
      -- (a class that names two other types, `SlashAction β G α`: the type after the first
      -- `over` is its `par 1`, the one after the second its `par 2`, and it is one structure)
      -- (where the phrase has such a class, a class over `par 1` alone is over the first type:
      -- `an oriented module $M$ over $K$ and over $I$`, a module over `K` alone)
      | some s2 => if c.hasParAt 2 then [c.instPars [.par 0, s, s2]] else
          if c.hasParAt 1 then (if twoOthers then [c1] else [c1, c.instPars [.par 0, s2]]) else [c1]
      | none => [c1]
    | none => [c]
  if cls.any (Ty.hasParAt 2) then
    fail E.finding (quoted (n.sing.filterMap fun i => match i with | .w w => some w | _ => none) ++
      w!" is over two types that the article binds: name both (… $" ++ v ++ w!"$ over $G$ and over $W$)")
  -- (the second noun: its classes over its own other type)
  let (said, cls) : List (List Ty × List Tm) × List Ty ← match second? with
    | none => pure (said, cls)
    | some (_, ms2, n2, k2) => do
      let st ← get
      let found : Option Nat := match Elab.lookupLocal outer k2 with
        | some (_, .kind m) => some m
        | _ => (st.envBinders ++ st.fixed.map (·.2)).findSome? fun b =>
            if b.name == k2 then (match b.ty with | .kind m => some m | _ => none) else none
      let some m2 := found
        | fail E.finding (w!"$" ++ k2 ++ w!"$ is no ring or field that the article has bound: bind it first (Let $" ++ k2 ++ w!"$ be a field.)")
      let nounCls2 : List Ty := ((kindParts n2.pred).map (·.1)).getD []
      let ms2 ← ms2.mapM (pickOf nounCls2)
      let some said2 := ([n2.pred] ++ ms2.map (·.pred)).mapM kindParts | fail E.unsupported
      let cls2 := (said2.flatMap (·.1)).map (Ty.instPars [.par 0, .tvar m2])
      pure (said ++ said2, (cls ++ cls2).eraseDups)
  -- (what a word that the article defines says of the type: `a reduced ring $R$`)
  let others := said.flatMap (·.2)
  let conOf (t : Ty) : Option Nat := t.conApp.map (·.1)
  let gives (a b : Ty) : Bool := a != b && V.givesClass [a] b
  -- (a class that another of the phrase gives is said by it)
  let kept := cls.filter fun c => !cls.any (gives · c)
  -- two structures of one class on the type
  let isProp (t : Ty) : Bool := (conOf t).any fun c => ((V.tycon? c).map (·.prop)).getD false
  let dataOf (t : Ty) : List Nat := match conOf t with
    | some c => (V.classesFrom c).filter fun d => !(((V.tycon? d).map (·.prop)).getD false)
    | none => []
  let name (t : Ty) : Codes := ((conOf t).bind fun c => (V.tycon? c).map (·.name)).getD w!"structure"
  for (a, i) in kept.zipIdx do
    for b in kept.drop (i + 1) do
      -- (over two different types, `Module A M` and `Module R M`, two structures may be one
      -- class)
      let overDiff : Bool := match a.conApp, b.conApp with
        | some (_, s :: _ :: _), some (_, t :: _ :: _) => s != t
        | _, _ => false
      if !isProp a && !isProp b && !overDiff && (dataOf a).any (dataOf b).contains then
        fail E.finding (w!"`" ++ name a ++ w!"` and `" ++ name b ++ w!"` would be two structures of one kind on $" ++ v ++ w!"$: the vocabulary has no class for both together")
  -- a property is said of a structure that is there
  for a in kept do
    if let some c := conOf a then
      for need in ((V.tycon? c).map (·.needs)).getD [] do
        let needTy : Ty := match a with | .tapp _ x => V.classAt need x | _ => .tcon need
        -- (a class over the other type needs its classes over that type too)
        let needTy := match a.conApp with
          | some (_, [s, _]) => needTy.instPars [.par 0, s]
          -- (a class that names two other types, `par 2` before `par 1`: what it needs over
          -- another type is over the first of the two, a module over the ring)
          | some (_, [w, s, _]) => needTy.instPars [.par 0, s, w]
          | _ => needTy
        if !V.givesClass kept needTy then
          fail E.finding (w!"`" ++ name a ++ w!"` is said of a type with the structure `" ++
            (((V.tycon? need).map (·.name)).getD w!"structure") ++ w!"`, which this noun phrase does not give $" ++ v ++ w!"$")
      -- (a class over another type: that type has what the class asks of it, a ring)
      if let some (_, [Ty.tvar m, _]) := a.conApp then
        let s : Ty := .tvar m
        if other == some s || other2 == some s || second?.isSome then
          for need in ((V.tycon? c).map (·.argNeeds)).getD [] do
            -- (or a property that the binder of the other type states of it: the ordered ring
            -- of a convex space, `IsStrictOrderedRing R`)
            if !V.givesClass ((← Elab.classesOf m) ++ (← Elab.propsOf m)) (V.classAt need s) then
              fail E.finding (w!"`" ++ name a ++ w!"` is over a type with the structure `" ++
                (((V.tycon? need).map (·.name)).getD w!"structure") ++ w!"`, which " ++ (← Elab.tyName s) ++ w!" was bound without")
      -- (a property over two other types, `par 2` before `par 1`: what it asks of the first is
      -- over the second, `a module $M$ over $A$ and over $R$ with compatible scalars` asks that
      -- `A` be an algebra over `R`, Mathlib `IsScalarTower R A M`; in the other order it is
      -- refused, with the order to write)
      if isProp a then
        if let some (_, [Ty.tvar mw, Ty.tvar m, _]) := a.conApp then
          for need in ((V.tycon? c).map (·.argNeeds)).getD [] do
            let needTy := (V.classAt need (.tvar m)).instPars [.par 0, .tvar mw]
            if !V.givesClass ((← Elab.classesOf m) ++ (← Elab.propsOf m)) needTy then
              fail E.finding (w!"`" ++ name a ++ w!"` asks that " ++ (← Elab.tyName (.tvar m)) ++ w!" have the structure `" ++
                (((V.tycon? need).map (·.name)).getD w!"structure") ++ w!"` over " ++ (← Elab.tyName (.tvar mw)) ++
                w!", which it was bound without: the first type after `over` is the algebra, the second its ring (… over $A$ and over $R$, after `let $A$ be an algebra over $R$`)")
  let k ← Elab.bindType v (kept.filter (!isProp ·)) (kept.filter isProp)
  let at_ : List Ty := kept.map (Ty.instPars [.tvar k])
  -- (a type over another: the notation between the two, `av` of a scalar and a vector, is
  -- read from here on)
  for c in at_ do
    if let some (j, [s, _]) := c.conApp then
      if ((V.tycon? j).map (·.args)) == some [.par 1] && s != .tvar k then
        Elab.ensureMaps (.fn (.tvar k) s)
    -- (a type over two others by one class: the entries of three types are read at the three)
    if let some (j, [w, s, _]) := c.conApp then
      if ((V.tycon? j).map (·.args.length)) == some 2 && s != .tvar k && w != .tvar k then
        Elab.ensureOverTwo (.tvar k) s w
  -- a notion of the article is said of a type with the structures that it was defined with
  -- (a word with a number about the type and the type that it is over, `an action set $X$ over
  -- $G$ of pretransitivity degree $n$`: its constant is at the two types, and the classes that
  -- it needs of the other type are those that this type was bound with)
  let others := others.map (Tm.instPars ([.tvar k] ++ other.toList))
  let otherCls : List Ty ← match other with
    | some (.tvar m) => Elab.classesOf m
    | _ => pure []
  for o in others do
    if let some c := ((V.needsOf o).filter fun c => !V.givesClass (at_ ++ otherCls) c).head? then
      let cname := ((conOf c).bind fun c => (V.tycon? c).map (·.name)).getD w!"structure"
      fail E.finding (w!"a word of this noun phrase is said of a type with the structure `" ++
        cname ++ w!"`, which this noun phrase does not give $" ++ v ++ w!"$")
  -- (a set has no class: nothing is asked of the type)
  pure (some ⟨v, .kind k, if at_.isEmpty && others.isEmpty then none else
    some (.lam (.kind k) .tt (Elab.conjAll (at_.map Tm.inst ++ others)))⟩)

/-- The argument of a variable of a phrase, at the type of that variable: a number as a real
number, an object of the type, or a numeral as an element of a type that the article binds
(`conjugate to $1$`, in a group). -/
def slotArg (v : Tm × Ty) (t : Ty) : M Tm := do
  if t == .real then Elab.asReal v else if v.2 == t then pure v.1 else
  match v.2, t with
  | .real, .tvar k => Elab.numeralAt v.1 k
  | _, _ => fail E.type

/-- Read a noun phrase (without its determiner). -/
def nounPhrase1Core (np : List Chunk) (outer : Scope := []) : M BindInfo := do
  -- a noun of types: `a group $G$`
  if let some b ← kindPhrase? np false outer then return b
  -- a map with its signature between types that the article binds (`a homomorphism
  -- $\varphi\colon G\to H$`): the words of the vocabulary about maps are read between its two
  -- types from here on
  let mut sigTy : Option Ty := none
  for c in np do
    if let .m ts := c then
      if let some (.sig nm d c') := Math.parseSig ts then
        -- (the signature of the map, for the notions said of it, `objShape`)
        if let .id f := nm then
          modify fun st => { st with objSigs := (st.curEnv, f, d, c') :: st.objSigs.filter (·.2.1 != f) }
        let st0 ← get
        let t : Option Ty ← tryCatch (do
            let ds ← domainsOf false d outer
            let (ct, _) ← domainOf false c' outer
            match ds with
            | [(dt, _)] => pure (some (Ty.fn dt ct))
            | _ => pure none) fun _ => pure none
        set st0
        if let some t := t then
          Elab.ensureMaps t
          sigTy := some t
  -- (the types that the phrase names, for the finding about a word that a type has no class for)
  let tyVars0 := (← get).tyVars
  let namedTys : List Nat := (np.filterMap fun c => match c with
    | .m [.id v] => match lookupLocal outer v with
      | some (_, .kind k) => some k
      | _ => (tyVars0.zipIdx.reverse.find? fun (e : (Codes × List Ty) × Nat) => e.1.1 == v).map (·.2)
    | _ => none)
  -- `fixed` before a noun phrase marks a parameter: the binder is the same without it
  -- (`for every fixed real $c>0$`)
  -- (not the word of a noun, `fixed point`)
  let V0 := (← get).vocab
  let np := match np with
    | .w w :: c :: rest =>
      let fixedNoun := match c with
        | .w w' => V0.nouns.any fun n => (n.sing.take 2 == [.w w!"fixed", .w w'] || n.plural.take 2 == [.w w!"fixed", .w w'])
        | _ => false
      if w == w!"fixed" && !fixedNoun then c :: rest
      -- (`an arbitrary element of $G$`, `a given group`: the same noun phrase)
      else if (w == w!"arbitrary" || w == w!"given") && (match c with | .w _ => true | _ => false) then c :: rest
      else np
    | _ => np
  -- `a continuous function $f$ on $[0,1]$`: the function `f\colon[0,1]\to\mathbb{R}`
  -- (not where the vocabulary has a noun `… function on …` with the word before,
  -- `distribution function on $[0,1]^2$`)
  let np :=
    let fixedBefore (prev : Option Codes) : Bool := V0.nouns.any fun n =>
      (List.range n.sing.length).any fun i =>
        n.sing[i]? == some (.w w!"function") &&
        (n.sing[i + 1]? == some (.w w!"on") || (n.sing[i + 1]? == some .v && n.sing[i + 2]? == some (.w w!"on"))) &&
        (i == 0 || match prev with
          | some w => n.sing[i - 1]? == some (.w w)
          | none => false)
    let sig (v d : List MTok) : List MTok := v ++ [.sym 58] ++ d ++ [.cmd w!"to", .id w!"\\mathbb{R}"]
    let single (v : List MTok) : Bool := match v with | [.id _] => true | _ => false
    let rec go : Nat → Option Codes → List Chunk → List Chunk
      | 0, _, cs => cs
      | k + 1, prev, cs => match cs with
        | .w fw :: .m v :: .w o :: .m d :: rest =>
          if (fw == w!"function" || fw == w!"functions") && (o == w!"on" || o == w!"over") && single v && !fixedBefore prev then .w fw :: .m (sig v d) :: rest
          else .w fw :: go k (some fw) (.m v :: .w o :: .m d :: rest)
        | .w fw :: .w o :: .m d :: .m v :: rest =>
          if fw == w!"function" && (o == w!"on" || o == w!"over") && single v && !fixedBefore prev then .w fw :: .m (sig v d) :: rest
          else .w fw :: go k (some fw) (.w o :: .m d :: .m v :: rest)
        | .w fw :: .m v :: .w df :: .w o :: .m d :: rest =>
          if fw == w!"function" && df == w!"defined" && o == w!"on" && single v then .w fw :: .m (sig v d) :: rest
          else .w fw :: go k (some fw) (.m v :: .w df :: .w o :: .m d :: rest)
        -- (`every continuous function on $[a,b]$`: a function without a letter, on a set)
        | .w fw :: .w o :: .m d :: rest =>
          if (fw == w!"function" || fw == w!"functions") && (o == w!"on" || o == w!"over") && !fixedBefore prev
              && (match rest with | .m _ :: _ => false | _ => true) then
            .w fw :: .m (sig [.id w!"\\everyobj"] d) :: rest
          else .w fw :: go k (some fw) (.w o :: .m d :: rest)
        | .w w :: rest => .w w :: go k (some w) rest
        | c :: rest => c :: go k none rest
        | [] => []
    go (np.length + 1) none np
  -- `every $x\in[0,1]$` in a list of binders (`for every positive integer $n$ and every
  -- $x\in[0,1]$`): a variable and its domain
  match np with
  | [.m ts] =>
    match Grammar.binderMath ts with
    | some ([v], d) => do
      -- (the predicate is stated where the variable is bound)
      let (ty, p) ← binderDomain [v] d outer
      return ⟨v, ty, p.map (shift 1 0)⟩
    | _ => pure ()
  | _ => pure ()
  -- `Let $M$ be the midpoint of $A$ and $B$` (the binder `@the midpoint of $A$ and $B$ $M$`):
  -- the variable is the value of a notion of the vocabulary, with its arguments
  match np with
  | .w w :: rest =>
    if w == w!"@the" then
      let some (.m vts) := rest.getLast? | fail E.unsupported
      let some v := varName vts | fail E.unsupported
      let cs0 := rest.dropLast
      let V := (← get).vocab
      let elabArgs (args : List (List MTok)) : M (List (Tm × Ty)) := args.mapM fun a => do
        let some m := Math.parseFormula a | fail E.unsupported
        Elab.term 100000 outer none m
      let fits (na : Notion × List (List MTok)) : M Unit := do
        let _ ← applyAll na.1.value na.1.ty na.1.doms (← elabArgs na.2)
      let candsOf (cs : List Chunk) := V.notions.filterMap fun n => (Notation.matchSlots n.name cs []).map fun a => ((n, a), ([] : List Chunk))
      -- (`the closure of $A$`, of a subset `A` of `X`: in the space of the complement of `A`,
      -- where no notion with these words fits `A` itself)
      let stc ← get
      let anyFits (cs : List Chunk) : M Bool := do
        let ok ← (candsOf cs).anyM fun c => tryCatch (do fits c.1; pure true) fun _ => pure false
        set stc
        pure ok
      let cs2 : Option (List Chunk) := match cs0.getLast? with
        | some (.m [.id k]) =>
          (stc.complements.find? (fun ((e, n, _) : Nat × Codes × List MTok) => n == k && (e == stc.curEnv || stc.curProved == some e))).map
            fun (_, _, cts) => cs0 ++ [.w w!"@in", .m cts]
        | _ => none
      let cs ← match cs2 with
        | some c2 => do
          if !(candsOf c2).isEmpty && !(← anyFits cs0) then pure c2 else pure cs0
        | none => pure cs0
      let cands := candsOf cs
      match ← theMeaningBy (fun (na : Notion × List (List MTok)) => (na.1.ty, na.1.value)) (·.1.field) fits cs cands with
      | some ((n, args), _) =>
        let ts ← elabArgs args
        let (val, vty) ← applyAll n.value n.ty n.doms ts
        -- (the value is in the scope of the variables before this one)
        let k := if outer.isEmpty then 1 else 2
        -- a number or an object of a field's type; a function or a set, value by value
        let ptwise (a : Ty) (isSet : Bool) : Tm :=
          let l := Tm.app (.loc 1) (.loc 0)
          let r := Tm.app (shift (k + 1) 0 val) (.loc 0)
          Tm.all a (if isSet then .iff l r else .eq l r)
        let body? : Option Tm :=
          if vty == .real || Elab.isBase vty then some (Tm.eq (.loc 0) (shift k 0 val)) else
          match vty with
          | .fn a .prop => some (ptwise a true)
          -- (a function of two points, `let $C$ be the copula associated with $\gamma$`)
          | .fn a (.fn a2 b2) =>
            if b2 == .real || Elab.isBase b2 then
              some (Tm.all a (Tm.all a2 (Tm.eq (.app (.app (.loc 2) (.loc 1)) (.loc 0))
                (.app (.app (shift (k + 2) 0 val) (.loc 1)) (.loc 0)))))
            -- (a set of pairs, `let $E$ be the edge set of $G$`: pair by pair)
            else if b2 == .prop then
              some (Tm.all a (Tm.all a2 (Tm.iff (.app (.app (.loc 2) (.loc 1)) (.loc 0))
                (Notation.headBeta 8 (.app (.app (shift (k + 2) 0 val) (.loc 1)) (.loc 0))))))
            else none
          | .fn a b => if b == .real || Elab.isBase b then some (ptwise a false) else none
          | _ => none
        let some body := body? | fail E.unsupported
        return ⟨v, vty, some (Tm.lam vty .tt body)⟩
      | none => fail E.noun ((wordsOf cs).intersperse [32]).flatten
  | _ => pure ()
  -- `every $M_r$`, `for every fixed $l$`: no noun says what the variable ranges over
  if (wordsOf np).isEmpty then
    fail E.finding w!"a variable without a noun or a domain: say what it ranges over (every integer $n$, every $x\\in A$)"
  -- `every such $\gamma$`: the conditions are in an earlier sentence
  if (wordsOf np).head? == some w!"such" then
    fail E.finding w!"`such` refers to conditions stated earlier: state them here (every $x$ with …)"
  -- `a small $\zeta>0$`: how small is not said
  if (wordsOf np).head? == some w!"small" || (wordsOf np).head? == some w!"large" then
    fail E.finding w!"`small` and `large` alone are not read: say `sufficiently small` (`large`), or give a bound"
  modify fun st => { st with sigDom := st.sigDomPreset, sigCod := st.sigCodPreset, pendingSeq := false }
  let st ← get
  let V := st.vocab
  -- `a set of measure zero $S$` (as `Let $S$ be a set of measure zero` is read): a modifier
  -- that follows its noun stands after the variable
  let rec hoist : Nat → List Chunk → List Chunk
    | 0, np => np
    | f + 1, np =>
      match np.getLast? with
      | some (.m v) =>
        let ws := np.dropLast
        let words (cs : List Chunk) : Bool := cs.all fun c => match c with | .w _ | .p 45 => true | _ => false
        -- (a noun that ends in a fixed formula, `vector space over $\mathbb{R}$ $V$`: as it is)
        let fixedNoun := V.nouns.any fun n => n.sing.any (fun i => match i with | .m _ => true | _ => false) &&
          (List.range ws.length).any fun k => match matchPhrase n.sing (ws.drop k) with
            | some (none, []) => true
            | _ => false
        if fixedNoun then np else
        -- (a modifier with formulas, `a vector in $\mathbb{R}^n$ $x$`: the shortest ending of
        -- the words that is one, after words only)
        if !words ws then
          let hitS := (List.range ws.length).findSome? fun k0 =>
            let k := k0 + 1
            if k ≥ ws.length then none else
            let head := ws.take (ws.length - k)
            let tail := ws.drop (ws.length - k)
            if !words head then none else
            -- (not a noun after a formula, `$p$-group`: the formula is a modifier before it)
            let nounEnd := match tail with
              | [.m _, .p 45, .w w] => V.nouns.any fun n => n.sing == [.w w] || n.plural == [.w w]
              | _ => false
            if !nounEnd && V.mods.any (fun m => !m.prenominal && Notation.hasSlots m.phrase &&
                (Notation.matchSlots m.phrase tail []).isSome) then some k else
            -- (a noun's complement, `subgroup of $G$ $H$`)
            match tail with
            | [.w w, .m _] =>
              if V.nouns.any (fun n => match n.arg with
                | some (ws, _, _) => ws.contains (Grammar.lower w)
                | none => false) then some k else none
            | _ => none
          match hitS with
          | some k => hoist f (ws.take (ws.length - k) ++ [.m v]) ++ ws.drop (ws.length - k)
          | none => np
        else
        -- (a noun with a hyphen, `right-hand side Lipschitz in the second variable`)
        let hit := V.mods.findSome? fun m =>
          if m.prenominal || Notation.hasSlots m.phrase || m.phrase.length ≥ ws.length then none else
          let tail := ws.drop (ws.length - m.phrase.length)
          match matchPhrase m.phrase tail with
          | some (none, []) => some m.phrase.length
          | _ => none
        match hit with
        | some k => hoist f (ws.take (ws.length - k) ++ [.m v]) ++ ws.drop (ws.length - k)
        | none => np
      | _ => np
  let np := hoist 3 np
  -- prenominal modifiers
  -- (each is the list of the vocabulary's modifiers with those words: the noun's type
  -- decides between them)
  let rec pre : Nat → List Chunk → List (List Chunk × List Modifier) → List (List Chunk × List Modifier) × List Chunk
    | 0, cs, acc => (acc.reverse, cs)
    | f + 1, cs, acc =>
      let cands := V.mods.filterMap (fun m => if m.prenominal then
          if Notation.hasSlots m.phrase then (Notation.matchPrefix m.phrase cs []).map fun (_, r) => (m, r) else
          (matchPhrase m.phrase cs).bind fun (v, r) => if v.isNone then some (m, r) else none
        else none)
      match (cands.map (·.2.length)).min? with
      | some k => pre f (cs.drop (cs.length - k)) ((cs, (cands.filter (·.2.length == k)).map (·.1)) :: acc)
      | none => (acc.reverse, cs)
  let (pmAll, rEnd) := pre 4 np []
  -- notions of the article before the noun (`an LTD copula $C$`)
  let rec matchName : List Codes → List Chunk → Option (List Chunk)
    | [], cs => some cs
    | w :: ws, .w v :: cs => if v == w then matchName ws cs else none
    | w :: ws, .p 45 :: cs => if w == w!"-" then matchName ws cs else none
    | _, _ => none
  let rec preN : Nat → List Chunk → List Nat → List Nat × List Chunk
    | 0, cs, acc => (acc.reverse, cs)
    | f + 1, cs, acc =>
      match st.notions.findSome? (fun (ph, i) => (matchName ph cs).map (i, ·)) with
      | some (i, r) => preN f r (i :: acc)
      | none => (acc.reverse, cs)
  -- a noun's complement (`subgroup of $G$`): the relation to the object it names, as a
  -- predicate of the variable, stated where the variable is bound (as a modifier's)
  let nounArg (n : Noun) (rest : List Chunk) (var : Option (List MTok) := none) : M (List Tm × List Chunk) := do
    -- (a noun that needs a complement, without one: the set of the variable's domain, `Let
    -- $W\subset K$ be a subfield.`, `Let $I\subseteq R$ be an ideal.`)
    let implicit : M (List Tm × List Chunk) := do
      let some (_, aty, rel) := n.arg | fail E.type
      let some ts := var | fail E.type
      let some ([_], d) := Grammar.binderMath ts | fail E.type
      let x := match d with
        | .app (.id s) [x] => if s == w!"@subsets" || s == w!"@psubsets" then x else d
        -- (`a subgroup $H\le G$`: of `G`)
        | .ival (.neg (.id inf)) b true false => if inf == w!"\\infty" && n.ty != .real then b else d
        | _ => d
      let sc : Scope := [([], n.ty)] ++ (if outer.isEmpty then [] else [([], n.ty)]) ++ outer
      let (a, aty') ← Elab.term 100000 sc none x
      if aty' != aty then fail E.type
      let r := Notation.betaApply rel [a, .loc 0]
      -- (the membership that the domain states already, `an element $g\in G$`: nothing more)
      if r == Tm.app a (.loc 0) then return ([], rest)
      pure ([Tm.lam n.ty .tt r], rest)
    -- (a complement that the noun may have: the domain's set, if the variable has one)
    -- (a noun with a complement, `normal subgroup of $G$`, needs it: alone, it would say
    -- less than the noun means)
    -- (said of a subject without the complement, `$H$ is a normal subgroup`, `$x$ is a unit`:
    -- the subject is an element or a set of elements of a type that the article binds, and
    -- the noun is said of that type as a whole. In a binder the letter has no type yet, and
    -- the complement gives it)
    let whole : M (Option (List Tm × List Chunk)) := do
      match (← get).subjTyPreset, n.arg with
      | some t, some (_, .fn (.tvar k) .prop, rel) =>
        -- (an element, a set of elements, or a relation between elements)
        if t != .tvar k && t != .fn (.tvar k) .prop && t != .fn (.tvar k) (.fn (.tvar k) .prop) then pure none else
        let a : Tm := .lam (.tvar k) .tt .tt
        let r := Notation.betaApply rel [a, .loc 0]
        if r == Tm.app a (.loc 0) then pure (some ([], rest)) else pure (some ([Tm.lam n.ty .tt r], rest))
      | _, _ => pure none
    let optional : M (List Tm × List Chunk) := do
      if n.needsArg then
        let st0 ← get
        return ← tryCatch implicit fun e => do
          set st0
          match ← whole with
          | some r => pure r
          | none =>
            -- (a noun of the sets or elements of a type that the article binds, in a binder
            -- without the complement: the letter has no type, and the finding says so)
            match n.arg with
            | some (ws, .fn (.tvar _) .prop, _) =>
              let words := n.sing.filterMap fun i => match i with | .w w => some w | _ => none
              let art : Codes := match words.head? >>= List.head? with
                | some ch => if [97, 101, 105, 111, 117].contains ch then w!"an " else w!"a "
                | none => w!"a "
              let phrase := (words.intersperse [32]).flatten
              fail E.finding ([34] ++ phrase ++ w!"\" is read with its complement: say which object it is " ++
                (ws.headD w!"of") ++ w!" (" ++ art ++ phrase ++ [32] ++ (ws.headD w!"of") ++ w!" $X$)")
            | _ => throw e
      let st0 ← get
      tryCatch implicit fun e => do
        set st0
        if let some r ← whole then return r
        -- (a complement that is the membership the variable's domain states, `an element
        -- $g\in G$`: nothing more to say, where the domain is read in another scope)
        let some (ws, _, rel) := n.arg | throw e
        let domainSays : Bool := match var with
          | some ts => (Grammar.binderMath ts).isSome && Notation.betaApply rel [.glob 1000000, .loc 0] == Tm.app (.glob 1000000) (.loc 0)
          | none => false
        if domainSays then return ([], rest)
        let words := n.sing.filterMap fun i => match i with | .w w => some w | _ => none
        let art : Codes := match words.head? >>= List.head? with
          | some ch => if [97, 101, 105, 111, 117].contains ch then w!"an " else w!"a "
          | none => w!"a "
        let phrase := (words.intersperse [32]).flatten
        fail E.finding ([34] ++ phrase ++ w!"\" is read with its complement: say which object it is " ++
          (ws.headD w!"of") ++ w!" (" ++ art ++ phrase ++ [32] ++ (ws.headD w!"of") ++ w!" $X$)")
    match n.arg, rest with
    | some (ws, aty, rel), .w w :: .m ts :: rest' =>
      if !ws.contains (Grammar.lower w) then return ← optional
      let some mt := Math.parseFormula ts | fail E.unsupported
      let sc : Scope := [([], n.ty)] ++ (if outer.isEmpty then [] else [([], n.ty)]) ++ outer
      let (a, aty') ← Elab.term 100000 sc none mt
      -- (a complement of another kind, `a subset of $\mathbb{R}$` where the noun is one of the
      -- subsets of a type that a sentence binds: the finding names the noun and the kinds)
      let a ← if aty' == aty then pure a else if aty == .real then Elab.asReal (a, aty') else
        fail E.type ([34] ++ ((n.sing.filterMap fun i => match i with | .w w => some w | _ => none).intersperse [32]).flatten ++
          w!"\" with the complement $" ++ Grammar.toksName ts ++ w!"$: " ++ (← Elab.kindName aty') ++ w!" where " ++
          (← Elab.kindName aty) ++ w!" is expected")
      -- (the domain of the complement's signature, where the relation takes it)
      if n.argOnDomain then
        let stD ← get
        let dom? : Option MT := match mt with
          | .id f => (stD.sigDoms.find? fun (e, g, _, _) => g == f && (e == stD.curEnv || stD.curProved == some e)).map (·.2.2.1)
          | _ => none
        let domTm ← match dom? with
          | some d => do
            let (_, p) ← domainOf false d sc
            pure (p.getD (.lam .real .tt .tt))
          | none => pure (.lam .real .tt .tt)
        return ([Tm.lam n.ty .tt (Notation.betaApply rel [domTm, a, .loc 0])], rest')
      let main := Tm.lam n.ty .tt (Notation.betaApply rel [a, .loc 0])
      -- (a second complement, `… indexed by $I$`: the noun is read only with it)
      match n.arg2 with
      | none => pure ([main], rest')
      | some (ws2, aty2, rel2) =>
        let k := ws2.length
        let words : List Codes := (rest'.take k).filterMap fun c => match c with
          | .w w => some (Grammar.lower w)
          | _ => none
        if words != ws2 then fail E.type
        let .m ts2 :: rest'' := rest'.drop k | fail E.type
        let some mt2 := Math.parseFormula ts2 | fail E.unsupported
        let (b, bty) ← Elab.term 100000 sc none mt2
        if bty != aty2 then fail E.type
        pure ([main, Tm.lam n.ty .tt (Notation.betaApply rel2 [b, .loc 0])], rest'')
    | some _, _ => optional
    | none, _ => pure ([], rest)
  -- a noun's predicate; a noun of maps meant on a domain takes the domain of the signature
  let nounPred (n : Noun) : M Tm := do
    -- (`a bijection $\sigma\colon A\to B$` of sets of real numbers, `an injection`, `a
    -- surjection`: as `a bijective function`, between the sets of its signature)
    if n.ty == .fn .real .real && !n.onDomain then
      let ws := n.sing.filterMap fun i => match i with | .w w => some w | _ => none
      let adj : Option (List Codes) :=
        if ws == [w!"bijection"] then some [w!"bijective"]
        else if ws == [w!"injection"] then some [w!"injective"]
        else if ws == [w!"surjection"] then some [w!"surjective"] else none
      if let some a := adj then
        let stS ← get
        if let some c := stS.sigCod then
          let d := stS.sigDom.getD (.lam .real .tt .tt)
          if let some body := fnOnto (.loc 0) a (shift 1 0 d) (shift 1 0 c) then return Tm.lam n.ty .tt body
        if let some d := stS.sigDom then
          if d != .lam .real .tt .tt then
            if let some body := fnAdjectiveOnNeg (.loc 0) a (shift 1 0 d) then return Tm.lam n.ty .tt body
    if !n.onDomain then return n.pred
    let some d := (← get).sigDom
      | fail E.finding (w!"a " ++ ((n.sing.filterMap fun i => match i with | .w w => some w | _ => none).intersperse [32]).flatten ++
          w!" is bound with its domain: $\\varphi\\colon G\\to H$")
    if n.onCodomain then
      let some c := (← get).sigCod | fail E.finding (w!"a map whose noun is about its codomain is bound with it: $\\varphi\\colon G\\to H$")
      return Tm.lam n.ty .tt (Notation.betaApply n.pred [shift 1 0 d, shift 1 0 c, .loc 0])
    pure (Tm.lam n.ty .tt (Notation.betaApply n.pred [shift 1 0 d, .loc 0]))
  -- (the chunks after the noun's variable, if one follows it)
  let afterVar (n : Noun) (v : Option (List MTok)) (r : List Chunk) : List Chunk :=
    match v, r with
    | none, .m ts :: r' =>
      let single := match ts with | [.id _] | [.cmd _] => true | _ => false
      if (Math.parseSig ts).isSome || (!(n.sing.all fun p => p != .v) && !r'.isEmpty && !single) then r else r'
    | _, _ => r
  -- the head: an article class, a vocabulary noun, or a variable with a signature
  -- (the article's own classes take precedence over the vocabulary's nouns)
  -- (`implicit`: adjectives of numbers came before, so a variable alone is a real number)
  let headOf (r00 : List Chunk) (implicit : Bool) : M ((Ty × List Tm × Option (List MTok) × List Chunk) × List Nat) := do
    -- (a noun of the article, `calm group`, is no notion before a noun)
    let (nms, r0) := if (matchWords st.nouns r00).isSome then ([], r00) else preN 4 r00 []
    let h : Ty × List Tm × Option (List MTok) × List Chunk ← do
      match matchWords st.nouns r0 with
      | some (i, r) => do
        let gty : Option Ty := (st.globs[i]?).map (·.ty)
        let a ← match gty with
          | some (.fn a .prop) => pure a
          | _ => fail E.type
        match r with
        | .m ts :: r' =>
          if (Math.parseSig ts).isSome then fail E.unsupported else pure (a, [.glob i], some ts, r')
        | _ => pure (a, [.glob i], none, r)
      | none =>
        -- (`a function $A:\CC\to\mathbb{R}$`: the signature says what the function is a
        -- function of, whatever noun `function` a field has)
        let sigAhead : Bool := match r0 with
          | .w w :: .m ts :: _ =>
            (w == w!"map" || w == w!"function" || w == w!"maps" || w == w!"functions") && (Math.parseSig ts).isSome
          | _ => false
        let cands := if sigAhead then [] else V.nouns.filterMap (fun n =>
            ((matchPhrase n.sing r0) <|> (matchPhrase n.plural r0)).map fun (v, r) => ((n, v), r))
        -- (nouns with the same words: their complements' types decide, `subset of $A$`)
        let fitsArg (nvr : Noun × Option (List MTok) × List Chunk) : M Unit := do
          let (n, v, r) := nvr
          -- (nouns of maps of different types: the signature's type decides, `a bijection
          -- $f\colon G\to H$`)
          let sigTs : Option (List MTok) := match v, r with
            | none, .m ts :: _ => if (Math.parseSig ts).isSome then some ts else none
            | some ts, _ => if (Math.parseSig ts).isSome then some ts else none
            | _, _ => none
          if let some ts := sigTs then
            if let some (.sig _ d c) := Math.parseSig ts then
              let ds ← domainsOf false d outer
              let (ct, _) ← domainOf false c outer
              if let [(dt, _)] := ds then
                let want := match ← mapType dt ct with
                  | some (mt, _) => mt
                  | none => Ty.fn dt ct
                -- (or a noun of a sort built from the two types, `a functor $F\colon C\to D$`)
                if want != n.ty && !builtOnSig n.ty dt ct then fail E.type
          -- (a noun of maps meant on a domain needs one: without a signature, another noun)
          else if n.onDomain && (← get).sigDomPreset.isNone then fail E.type
          -- (said of a subject, `$f$ is a homomorphism`: the noun of the subject's type)
          if sigTs.isNone then
            match (← get).subjTyPreset, n.ty with
            | some t, _ => if n.ty != t then fail E.type
            -- (a map between types that the article binds is bound with its signature)
            | none, .fn (.tvar _) c =>
              -- (a relation between the elements of a type is no map between two; nor is a
              -- noun whose complement names the type, `a binary operation $\\star$ on $X$`)
              let named : Bool := match n.arg with
                | some (preps, _, _) => r.any fun ch => match ch with | .w w => preps.contains w | _ => false
                | none => false
              if c != .prop && !Elab.isPredTy n.ty && !named then
                fail E.finding w!"a map between sets or structures of the article is bound with its signature: write $f\\colon X\\to Y$, or `a map $f$ from $X$ to $Y$`"
            | none, _ => pure ()
          -- (a variable with a domain, `an element $g\in G$`: the domain's type is the noun's)
          if sigTs.isNone then
            let varTs : Option (List MTok) := match v, r with
              | some ts, _ => some ts
              | none, .m ts :: _ => some ts
              | _, _ => none
            if let some ts := varTs then
              if let some ([_], d) := Grammar.binderMath ts then
                let (dty, _) ← domainOf false d outer
                if dty != n.ty then fail E.type
          -- (a noun without a complement before the complement of another with the same
          -- words, `sequence in $X$`: the other)
          if n.arg.isNone then
            match afterVar n v r with
            | .w w :: .m ts :: _ =>
              -- (only where the complement is of the other's type: `vector in $\mathbb{R}^n$`
              -- is no vector of a vector space)
              let st0 ← get
              let cty : Option Ty ← tryCatch (do
                  let some mt := Math.parseFormula ts | pure none
                  let sc : Scope := [([], n.ty)] ++ (if outer.isEmpty then [] else [([], n.ty)]) ++ outer
                  pure (some (← Elab.term 100000 sc none mt).2)) fun _ => pure none
              set st0
              if cands.any (fun ((n', _), _) => match n'.arg with
                  | some (ws, aty, _) => ws.contains (Grammar.lower w) && cty == some aty
                  | none => false) then fail E.type
            | _ => pure ()
          let varOf : Option (List MTok) := match v, r with
            | some ts, _ => some ts
            | none, .m ts :: _ => some ts
            | _, _ => none
          let _ ← nounArg n (afterVar n v r) varOf
        match ← theMeaningBy (fun (nvr : Noun × Option (List MTok) × List Chunk) => (nvr.1.ty, nvr.1.pred, nvr.2.1))
            (·.1.field) fitsArg r0 (cands.map fun ((n, v), r) => ((n, v, r), r)) (rethrow := true) with
        | some ((n, v, _), r) =>
          -- (a noun of a sort of one type of the article, `cochain complex in $C$`: the entries
          -- of one type at the sort where a built class makes it a category, `Elab.ensureBuiltSort`)
          if let .tapp (.tcon _) (.tvar _) := n.ty then Elab.ensureBuiltSort n.ty
          -- `a homomorphism $\varphi\colon G\to H$`: a noun of maps, with its signature
          let sigVar : Option (List MTok × List Chunk) := match v, r with
            | none, .m ts :: r' => if (Math.parseSig ts).isSome then some (ts, r') else none
            | some ts, r' => if (Math.parseSig ts).isSome then some (ts, r') else none
            | _, _ => none
          -- (`a functor $F\colon C\to D$`: a noun of a sort that a constructor builds from the
          -- two types of the signature binds its variable at that sort, `builtOnSig`; read only
          -- where the noun has such a sort, which no noun of maps has)
          let builtSig : Option (Codes × List Chunk) ← match sigVar, n.ty with
            | some (ts, r'), .tapp (.tapp (.tcon _) _) _ => do
              let some (.sig (.id f) d c) := Math.parseSig ts | pure none
              let st1 ← get
              let ok ← tryCatch (do
                  let ds ← domainsOf false d outer
                  let (ct, cp) ← domainOf false c outer
                  pure (match ds with
                    | [(dt, none)] => cp.isNone && builtOnSig n.ty dt ct
                    | _ => false)) fun _ => pure false
              if ok then pure (some (f, r')) else do set st1; pure none
            | _, _ => pure none
          if let some (f, r') := builtSig then
            -- (the entries about the sort, and of one type at it where it has a class of its own:
            -- the natural transformations between functors are its morphisms)
            Elab.ensureBuiltSort n.ty
            let (extra, rest) ← nounArg n r'
            return ((n.ty, [← nounPred n] ++ extra, some [.id f], rest), nms)
          match sigVar, (match n.ty with | .fn _ _ => true | t => Elab.isBase t) with
          | some (ts, r'), true =>
            let some (.sig (.id f) d c) := Math.parseSig ts | fail E.unsupported
            let ds ← domainsOf false d outer
            let (ct, cp) ← domainOf false c outer
            let [(dt, dp)] := ds | fail E.unsupported
            -- (a subset of a type that the article binds, as the domain or the codomain: the
            -- set is a domain of its own, `compileOne`; see the signature without a noun)
            let bound (t : Ty) : Bool := t.bound
            if (bound dt && dp.isSome) || (bound ct && cp.isSome) then
              fail E.finding (w!"the domain or the codomain of $" ++ f ++ w!"$ is a subset of a type, and the subset is read as a domain of its own where it is a letter that the result has bound before the map (Let $A$ be a subset of $X$ and let $f\\colon A\\to Y$ be a map.), and its elements where they are bound after the map (Let $a\\in A$.); a set that a formula gives, such as the product $A\\times B$ of two subsets, is named first (Let $S=A\\times B$.)")
            -- (a noun of a vocabulary's type of maps: a map of that type)
            if let some (mt, c) ← mapType dt ct then
              if mt != n.ty then fail E.type
              let (extra, rest) ← nounArg n r'
              return ((n.ty, [n.pred, mapSigPred mt dt ct c dp cp] ++ extra, some [.id f], rest), nms)
            if Ty.fn dt ct != n.ty then fail E.type
            let dom := (dp.map (shift 1 0)).getD (.lam dt .tt .tt)
            let cod := (cp.map (shift 1 0)).getD (.lam ct .tt .tt)
            modify fun st => { st with sigDom := some dom, sigCod := some cod, sigDoms := (st.curEnv, f, d, c) :: st.sigDoms.filter (·.2.1 != f) }
            let inDom : Tm := match dp with
              | some q => .app (shift 3 0 q) (.loc 0)
              | none => .tt
            let into : List Tm := match cp with
              | some p => [Tm.lam n.ty .tt (.all dt (.imp inDom (.app (shift 3 0 p) (.app (.loc 1) (.loc 0)))))]
              | none => []
            let (extra, rest) ← nounArg n r'
            pure (n.ty, [← nounPred n] ++ into ++ (← numeralsIn dt ct dp) ++ extra, some [.id f], rest)
          | _, _ =>
          if n.seq then modify fun st => { st with pendingSeq := true }
          let np0 ← nounPred n
          let (ty, ps, var, rest) : Ty × List Tm × Option (List MTok) × List Chunk := match v, r with
            -- `a copula $C$`: the variable follows a noun without a slot
            | none, .m ts :: r' =>
              let single := match ts with | [.id _] | [.cmd _] => true | _ => false
              if (Math.parseSig ts).isSome || (!(n.sing.all fun p => p != .v) && !r'.isEmpty && !single) then (n.ty, [np0], v, r)
              else (n.ty, [np0], some ts, r')
            | _, _ => (n.ty, [np0], v, r)
          let (extra, rest) ← nounArg n rest var
          pure (ty, ps ++ extra, var, rest)
        | none =>
          -- `$f:A\to B$`, optionally after the noun `map` or `function`
          let r1 := match r0 with
            | .w w :: r => if w == w!"map" || w == w!"function" || w == w!"maps" || w == w!"functions" then r else r0
            | _ => r0
          match r1 with
          | .m ts :: r => do
            -- `every positive $a\in J$`, `a rational $s\in(a,b)$`: after adjectives of
            -- numbers, a real variable (its domain, if written, says more)
            if implicit && r1.length == r0.length && (Math.parseSig ts).isNone then
              -- (a formula that is no variable, `a symmetric $2\times2$ matrix`: the
              -- adjectives belong to a noun after it)
              let relation := match Math.parseFormula ts with
                | some (.chain _ (_ :: _)) => true
                | _ => false
              let numeral := match ts.head? with | some (.digit _) => true | _ => false
              if !relation && (numeral || ts.contains (.cmd w!"times")) then fail E.type
              -- (a formula before a hyphen, `a finite $p$-group`: a modifier of the noun after it)
              if (match r with | .p 45 :: _ => true | _ => false) then fail E.type
              -- (`every positive $n$`: an index name is usually an integer; without a
              -- domain, what it ranges over is not said)
              let stI ← get
              let index := match ts.head? with
                | some (.id v) => Elab.isIndex stI v
                | _ => false
              if index && !ts.contains (.cmd w!"in") then
                fail E.finding w!"adjectives without a noun before an index name: say what it ranges over (every positive integer $n$)"
              return ((.real, [], some ts, r), nms)
            let sg ← liftO (Math.parseSig ts) E.noun (((wordsOf np).intersperse [32]).flatten)
            match sg with
            | .sig (.id f) d c => do
              -- a field (`u:\mathbb{R}^3\times[0,1)\to\mathbb{R}^3`)
              -- (a function on a power of an interval type of the vocabulary, `c:[0,1]^2\to\mathbb{R}`
              -- with the field `unitsquare`, is a function of its points, not a field)
              let onPoints := (← tryCatch (do
                  let ds ← domainsOf false d outer
                  pure (!ds.isEmpty && ds.all fun (t, p) => Elab.isBase t && p.isNone)) fun _ => pure false)
              match ← (if onPoints then pure none else fieldSig d c outer) with
              | some (info, ty) =>
                modify fun st => { st with fields := (f, info) :: st.fields }
                pure (ty, [], some [.id f], r)
              | none =>
              let ds ← domainsOf false d outer
              let (ct, cp) ← domainOf false c outer
              -- `a function $A:\mathcal C\to\mathbb{R}$` on a class of the article: a
              -- function of the objects of its type, whose values are asked for at the
              -- members of the class only
              match ds, cp with
              | [(dt, some (.glob gi))], none =>
                modify fun st => { st with varDoms := (st.curEnv, f, .glob gi) :: st.varDoms }
                pure (Ty.fn dt ct, [], some [.id f], r)
              | _, _ =>
              -- `$f\colon A\to B$` with sets `A`, `B` (of numbers, or of the elements of a
              -- structure, `$\varphi\colon G\to H$`): a function of the elements of `A`'s type
              -- that maps `A` into `B` (its values elsewhere are not used)
              match ds, cp with
              | [(dt, dp)], _ =>
                -- (a subset of a type that the article binds, as the domain or the codomain:
                -- the set is a domain of its own, `compileOne`. A map of the whole type
                -- would be another map, and what is said of it would be said of that one)
                let bound (t : Ty) : Bool := t.bound
                if (bound dt && dp.isSome) || (bound ct && cp.isSome) then
                  fail E.finding (w!"the domain or the codomain of $" ++ f ++ w!"$ is a subset of a type, and the subset is read as a domain of its own where it is a letter that the result has bound before the map (Let $A$ be a subset of $X$ and let $f\\colon A\\to Y$ be a map.), and its elements where they are bound after the map (Let $a\\in A$.); a set that a formula gives, such as the product $A\\times B$ of two subsets, is named first (Let $S=A\\times B$.)")
                -- (a vocabulary's type of maps between these elements: a map of that type)
                if let some (mt, c) ← mapType dt ct then
                  return ((mt, [mapSigPred mt dt ct c dp cp], some [.id f], r), nms)
                -- (`$a\colon\mathbb{N}\to\mathbb{R}$`: a sequence, whose terms are its values
                -- at the natural numbers, `0` elsewhere)
                let natDom := match d with
                  | .id n => n == w!"\\mathbb{N}" || n == w!"\\mathbb{N}_0"
                  | _ => false
                let seqPreds : List Tm := if natDom && dt == .real && ct == .real then
                    [.lam (.fn .real .real) .tt (.all .real (.imp (.not (.app (.prim .isNat) (.loc 0)))
                      (.eq (.app (.loc 1) (.loc 0)) (.num 0))))]
                  else []
                if !seqPreds.isEmpty then modify fun st => { st with pendingSeq := true }
                let dom := (dp.map (shift 1 0)).getD (.lam dt .tt .tt)
                let cod := (cp.map (shift 1 0)).getD (.lam ct .tt .tt)
                modify fun st => { st with sigDom := some dom, sigCod := some cod, sigDoms := (st.curEnv, f, d, c) :: st.sigDoms.filter (·.2.1 != f) }
                if cp.isNone then pure (Ty.fn dt ct, seqPreds, some [.id f], r) else
                -- (the predicates of the domains are stated where the variable is bound)
                let inDom : Tm := match dp with
                  | some p => .app (shift 3 0 p) (.loc 0)
                  | none => .tt
                let inCod : Tm := match cp with
                  | some p => .app (shift 3 0 p) (.app (.loc 1) (.loc 0))
                  | none => .tt
                pure (Ty.fn dt ct, seqPreds ++ [Tm.lam (.fn dt ct) .tt (.all dt (.imp inDom inCod))] ++ (← numeralsIn dt ct dp), some [.id f], r)
              | _, _ =>
              if ds.any (·.2.isSome) || cp.isSome then fail E.unsupported
              pure (tyWrap (ds.map (·.1)) ct, [], some [.id f], r)
            | _ => fail E.unsupported
          | _ => fail E.noun (((wordsOf np).intersperse [32]).flatten)
    pure (h, nms)
  -- the longest noun first: the words of a modifier may begin a noun (`prime number`,
  -- `composite number`); otherwise the modifiers before the noun (`odd prime`)
  let restAt (k : Nat) : List Chunk := match pmAll[k]? with
    | some (cs, _) => cs
    | none => rEnd
  let rec tryK : Nat → Nat → M (Nat × (Ty × List Tm × Option (List MTok) × List Chunk) × List Nat)
    | 0, k => do
      let (h, nms) ← headOf (restAt k) (k > 0)
      pure (k, h, nms)
    | f + 1, k =>
      if pmAll.length ≤ k then do
        let (h, nms) ← headOf rEnd (pmAll.length > 0)
        pure (pmAll.length, h, nms)
      else tryCatch (do
          let st1 ← get
          let (h, nms) ← headOf (restAt k) (k > 0)
          -- (a noun that is also a modifier, `idempotent`: before another noun, the modifier,
          -- `an idempotent element`)
          -- (or a noun after more modifiers, `a real symmetric $n\times n$ matrix`)
          let stops := [w!"that", w!"which", w!"of", w!"with", w!"such", w!"in", w!"on", w!"for", w!"over", w!"whose", w!"and"]
          let lead := h.2.2.2.takeWhile fun c => match c with
            | .w w => !stops.contains w
            | .m _ | .p 45 => true
            | _ => false
          let nounNext := match h.2.2.2 with
            | .w _ :: _ => lead.any fun c => match c with
              | .w w => V.nouns.any (fun n => n.sing.head? == some (.w w) || n.plural.head? == some (.w w)) ||
                -- (`map` and `function` before a signature, `a polynomial map $f\colon…$`)
                ([w!"map", w!"maps", w!"function", w!"functions"].contains w && lead.any fun c => match c with
                  | .m ts => (Math.parseSig ts).isSome
                  | _ => false)
              | _ => false
            | _ => false
          if nounNext && k < pmAll.length then
            let st2 ← get
            set st1
            -- (only where the modifiers before the other noun are of its type)
            tryCatch (do
                let (k', h', nms') ← tryK f (k + 1)
                if !((pmAll.take k').all fun (_, ms) => ms.any (·.ty == h'.1)) then fail E.type
                pure (k', h', nms')) fun _ => do set st2; pure (k, h, nms)
          else pure (k, h, nms)) fun _ => tryK f (k + 1)
  let (k, (ty, preds, var, r1), nms) ← tryCatch (tryK (pmAll.length + 1) 0) fun e => do
    -- (words of the vocabulary for types with a class that a type here was bound without)
    if e.code == E.noun then lacksClass np sigTy namedTys
    throw e
  -- (the subject's type chooses the head only, not the nouns of the phrases after it)
  modify fun st => { st with subjTyPreset := none }
  let pmGroups := pmAll.take k
  -- (a modifier with variables, `on $v$ vertices`: its predicate of their values, which are
  -- formulas in the scope of the binder, as the conditions below)
  let slotPred (m : Modifier) (cs : List Chunk) : M Tm := do
    -- (a modifier of maps meant on a domain: the domain of the signature)
    if m.onDomain then
      let some d := (← get).sigDom | fail E.type
      if m.onCodomain then
        let some c := (← get).sigCod | fail E.type
        return Tm.lam ty .tt (Notation.betaApply m.pred [shift 1 0 d, shift 1 0 c, .loc 0])
      return Tm.lam ty .tt (Notation.betaApply m.pred [shift 1 0 d, .loc 0])
    if !Notation.hasSlots m.phrase then return m.pred
    let some (args, _) := Notation.matchPrefix m.phrase cs [] | fail E.type
    let sc : Scope := [([], ty)] ++ (if outer.isEmpty then [] else [([], ty)]) ++ outer
    let ts ← (args.zip (Notation.slotTys args.length m.pred)).mapM fun (a, t) => do
      let some mt := Math.parseFormula a | fail E.unsupported
      let v ← Elab.term 100000 sc none mt
      slotArg v t
    pure (Tm.lam ty .tt (Notation.betaApply m.pred (ts ++ [.loc 0])))
  let pms ← pmGroups.mapM fun (cs, ms) => do
    let ms := ms.filter (·.ty == ty)
    if ms.isEmpty then fail E.type
    -- (of a sequence, `an increasing sequence`: the property of its terms, at the natural
    -- numbers)
    if (← get).pendingSeq && ty == .fn .real .real then
      let words := (ms.head?.map fun m => m.phrase.filterMap fun i => match i with | .w w => some w | _ => none).getD []
      if let some body := seqAdjective (.loc 0) words then return Tm.lam ty .tt body
    -- (of a real function on the domain of its signature, `a continuous function
    -- $f\colon[a,b]\to\mathbb{R}$`: the property on that domain)
    if ty == .fn .real .real then
      let words := (ms.head?.map fun m => m.phrase.filterMap fun i => match i with | .w w => some w | _ => none).getD []
      -- (`a surjective function $f\colon X\to Y$`: onto `Y`)
      if let some c := (← get).sigCod then
        let d := ((← get).sigDom).getD (.lam .real .tt .tt)
        if let some body := fnOnto (.loc 0) words (shift 1 0 d) (shift 1 0 c) then return Tm.lam ty .tt body
      if let some d := (← get).sigDom then
        if d != .lam .real .tt .tt then
          if let some body := fnAdjectiveOnNeg (.loc 0) words (shift 1 0 d) then return Tm.lam ty .tt body
          -- (a word of the vocabulary about a function on the whole line, `twice differentiable`,
          -- would say more than the text of a function on a smaller domain: refused)
          -- (not of a sequence, whose words are about its terms: `Cauchy`)
          let ofTerms : Bool := match d with
            | .lam _ _ (.app (.prim .isNat) (.loc 0)) | .lam _ _ (.app (.prim .isInt) (.loc 0))
            | .lam _ _ (.and (.app (.prim .isNat) (.loc 0)) _) | .lam _ _ (.and (.app (.prim .isInt) (.loc 0)) _) => true
            | _ => false
          if !ofTerms && ms.all (!·.onDomain) then
            fail E.finding (w!"`" ++ (words.intersperse [32]).flatten ++
              w!"` is said of a function on the whole line, and this function has a smaller domain: Leanify does not read it on the domain. Bind the function on $\\mathbb{R}$, or state the property on the domain in a formula")
    match ← theMeaning (fun (m : Modifier) => m.pred) (·.field) cs (ms.map (·, [])) with
    | some (m, _) => slotPred m cs
    | none => fail E.type
  let notionPreds ← nms.mapM fun i => do
    let some g := st.globs[i]? | fail E.type
    -- (a notion about a type that the article binds, of the objects of another type with the
    -- same structures: `a central element $h$ of $H$`)
    -- (with the variables of its result that the notion was defined with: those of the scope
    -- of the noun phrase, one binder further out than its own variable)
    let nm : List Codes := ((st.notions.find? (·.2 == i)).map (·.1)).getD []
    let ps ← notionParams outer i nm (chunksShape np)
    let (t, gty, _) ← Elab.globAtArgs i g.ty g.doms (ps.map (·.2) ++ [ty])
    let t := ps.foldl (fun acc (a : Tm × Ty) => Tm.app acc (shift 1 0 a.1)) t
    let gty := ps.foldl (fun (acc : Ty) _ => match acc with | .fn _ b => b | b => b) gty
    match gty with
    | .fn a .prop =>
      if a != ty then notionTypeMismatch i nm ty
      -- the notion is a predicate on its domain (copulas), which the noun phrase
      -- states first
      else pure t
    | _ => fail E.type
  -- (`a set of real numbers that is bounded above [and closed]`: the adjectives after
  -- `that is`, as modifiers after the noun)
  -- (`a polynomial that has no real roots`, `a graph which has a Hamiltonian cycle`: the
  -- modifiers `without real roots`, `with a Hamiltonian cycle`)
  let r1 : List Chunk := match r1 with
    | .w t :: .w h :: rest =>
      if (t == w!"that" || t == w!"which") && (h == w!"has" || h == w!"have" || h == w!"contains") then
        match rest with
        | .w n :: rest' => if n == w!"no" then .w w!"without" :: rest' else .w w!"with" :: rest
        | _ => .w w!"with" :: rest
      else r1
    | _ => r1
  let (rel, r1) : Bool × List Chunk := match r1 with
    | .w t :: .w i :: rest =>
      if (t == w!"that" || t == w!"which") && (i == w!"is" || i == w!"are") then (true, rest) else (false, r1)
    | _ => (false, r1)
  -- postnominal modifiers
  let rec post : Nat → Bool → List Chunk → List Tm → M (List Tm × List Chunk)
    | 0, _, cs, acc => pure (acc.reverse, cs)
    | f + 1, rel, cs, acc => do
      -- (`an integer greater than $1$ that is not prime`: a relative clause after a modifier)
      let (rel, cs) : Bool × List Chunk := if acc.isEmpty then (rel, cs) else match cs with
        | .w t :: .w i :: rest =>
          if (t == w!"that" || t == w!"which") && (i == w!"is" || i == w!"are") then (true, rest) else (rel, cs)
        | _ => (rel, cs)
      let cs := if rel && !acc.isEmpty then (match cs with
          | .w a :: rest => if a == w!"and" then rest else cs
          | .p 44 :: .w a :: rest => if a == w!"and" then rest else cs
          | .p 44 :: rest => rest
          | _ => cs) else cs
      -- (`a graph with $n$ vertices and minimum degree at least $k$`: `and` between the
      -- phrases of `with`)
      let cs := if acc.isEmpty then cs else match cs with
        | .w a :: rest =>
          let alt := Chunk.w w!"with" :: rest
          if a == w!"and" && V.mods.any (fun m => !m.prenominal && m.ty == ty &&
              (if Notation.hasSlots m.phrase then (Notation.matchPrefix m.phrase alt []).isSome
               else ((matchPhrase m.phrase alt).bind fun (v, _) => if v.isNone then some () else none).isSome)) then alt else cs
        | _ => cs
      -- (`a sequence that is either non-decreasing or non-increasing`: one of the modifiers
      -- before `or` and after it, each without `and` or a comma, which would leave open how
      -- far `or` reaches)
      let orParts : Option (List Chunk × List Chunk) := if !rel then none else do
        let k ← cs.findIdx? fun c => match c with | .w o => o == w!"or" | _ => false
        if k == 0 then none
        some (cs.take k, cs.drop (k + 1))
      let joins (ps : List Chunk) : Bool := ps.any fun c => match c with
        | .w a => a == w!"and" || a == w!"or" | .p 44 => true | _ => false
      let stO ← get
      let alt ← match orParts with
        | some (ca, cb) =>
          if joins ca then pure none else
          tryCatch (do
            let (pa, ra) ← post f true ca []
            let (pb, rb) ← post f true cb []
            let cb := cb.take (cb.length - rb.length)
            if !ra.isEmpty || pa.isEmpty || pb.isEmpty || joins cb then pure none else
            -- (of a sequence: the property of its terms, at the natural numbers, as before the
            -- noun)
            let seqPred (c : List Chunk) : M (Option Tm) := do
              if !((← get).pendingSeq && ty == .fn .real .real) then return none
              let c := c.filter fun ch => match ch with | .p 45 => false | _ => true
              let ws := c.filterMap fun ch => match ch with | .w w => some w | _ => none
              if ws.length != c.length then return none
              pure ((seqAdjective (.loc 0) ws).map (Tm.lam ty .tt ·))
            let a := (← seqPred ca) <|> conjPreds ty pa
            let b := (← seqPred cb) <|> conjPreds ty pb
            pure (do let a ← a; let b ← b; some (a, b, rb))) fun _ => pure none
        | none => pure none
      if let some (pa, pb, rb) := alt then
        post f rel rb (Tm.lam ty .tt (.or (.app (shift 1 0 pa) (.loc 0)) (.app (shift 1 0 pb) (.loc 0))) :: acc) else
      set stO
      let cands := V.mods.filterMap (fun m => if (rel || !m.prenominal) && m.ty == ty then
          if Notation.hasSlots m.phrase then (Notation.matchPrefix m.phrase cs []).map fun (_, r) => (m, r) else
          (matchPhrase m.phrase cs).bind fun (v, r) => if v.isNone then some (m, r) else none
        else none)
      -- (several fields with the words: those whose variables the formulas fit)
      let cands ← if (cands.map (·.1.field)).eraseDups.length > 1 then do
          let st ← get
          let fit ← cands.filterM fun (m, _) => do
            let ok ← tryCatch (do let _ ← slotPred m cs; pure true) fun _ => pure false
            set st
            pure ok
          pure (if fit.isEmpty then cands else fit)
        else pure cands
      -- (`a set of real numbers containing $0$`, `an open subset of $X$ containing $K$`: the
      -- object contains it, `x\in S`, or `x\subseteq S` of a set of the same elements)
      let containing : Option (MT × List Chunk) := match cs with
        | .w c :: .m ts :: rest =>
          if c != w!"containing" then none else
          match Math.parseFormula ts with
          | some (.chain _ (_ :: _)) | none => none
          | some x => some (x, rest)
        | _ => none
      if let some (x, rest) := containing then
        let v : Codes := w!"@obj"
        let sc : Scope := [(v, ty)] ++ (if outer.isEmpty then [] else [([], ty)]) ++ outer
        let (p, pty) ← Elab.term 100000 sc none (.app (.id w!"@contains") [.id v, x])
        if pty != .prop then fail E.type
        post f rel rest (Tm.lam ty .tt p :: acc) else
      -- (`a rational number contained in $I$`, `a neighbourhood of $x$ contained in $U$`: the
      -- object is an element, `y\in I`, or a subset, `N\subseteq U`, of it)
      let containedIn : Option (MT × List Chunk) := match cs with
        | .w c :: .w i :: .m ts :: rest =>
          if c != w!"contained" || i != w!"in" then none else
          match Math.parseFormula ts with
          | some (.chain _ (_ :: _)) | none => none
          | some x => some (x, rest)
        | _ => none
      if let some (x, rest) := containedIn then
        let v : Codes := w!"@obj"
        let sc : Scope := [(v, ty)] ++ (if outer.isEmpty then [] else [([], ty)]) ++ outer
        let (p, pty) ← Elab.term 100000 sc none (.app (.id w!"@contains") [x, .id v])
        if pty != .prop then fail E.type
        post f rel rest (Tm.lam ty .tt p :: acc) else
      -- (`primes of the form $4k+3$`, `of the form $2^n-1$`: a number that is the value of the
      -- formula for some values of its letters that nothing else binds, integers, natural numbers
      -- in an exponent)
      if let some (e, rest) := ofFormOf cs then
        if ty != .real then fail E.type
        let v : Codes := w!"@obj"
        let sc : Scope := [(v, ty)] ++ (if outer.isEmpty then [] else [([], ty)]) ++ outer
        post f rel rest (Tm.lam ty .tt (← ofFormBody sc v e) :: acc) else
      -- (`not coprime to $n$`: the negation of a modifier, as `that is not coprime to $n$`)
      let negated : Option (List Chunk) := if !cands.isEmpty then none else match cs with
        | .w n :: rest => if n == w!"not" then some rest else none
        | _ => none
      let neg ← match negated with
        | some cs' =>
          let ncands := V.mods.filterMap (fun m => if (rel || !m.prenominal) && m.ty == ty then
              if Notation.hasSlots m.phrase then (Notation.matchPrefix m.phrase cs' []).map fun (_, r) => (m, r) else
              (matchPhrase m.phrase cs').bind fun (v, r) => if v.isNone then some (m, r) else none
            else none)
          match ← theMeaning (fun (m : Modifier) => m.pred) (·.field) cs' ncands with
          | some (m, r) =>
            let p ← slotPred m cs'
            let np : Tm := match p with
              | .lam t d b => .lam t d (.not b)
              | p => .lam ty .tt (.not (.app (shift 1 0 p) (.loc 0)))
            pure (some (np, r))
          | none => pure none
        | none => pure none
      if let some (np, r) := neg then post f rel r (np :: acc) else
      match ← theMeaning (fun (m : Modifier) => m.pred) (·.field) cs cands with
      | some (m, r) => post f rel r ((← slotPred m cs) :: acc)
      | none =>
        -- (`a subgroup of $G$ of index $2$`: a modifier that ends in `in $v$`, without it,
        -- of the object the noun's complement names)
        let rels : List ((Modifier × List Chunk) × List Chunk) := match complementOf np with
          | some comp =>
            if !(V.nouns.any fun n => n.arg.isSome && n.ty == ty) then [] else
            V.mods.filterMap fun m => if m.prenominal || m.ty != ty then none else
              match m.phrase.reverse with
              | .v :: .w i :: front =>
                if i != w!"in" || !Notation.hasSlots front.reverse && front.isEmpty then none else
                (Notation.matchPrefix front.reverse cs []).map fun (_, r) =>
                  ((m, cs.take (cs.length - r.length) ++ [.w w!"in", .m comp] ++ r), r)
              | _ => none
          | none => []
        match ← theMeaning (fun (mc : Modifier × List Chunk) => mc.1.pred) (·.1.field) cs rels with
        | some ((m, cs2), r) => post f rel r ((← slotPred m cs2) :: acc)
        | none => pure (acc.reverse, cs)
  let (qms, r2) ← post 4 rel r1 []
  -- `a copula $C$ with maximal correlation $R=R(C)$`: the value of a function at the
  -- variable, named by the function's letter for the rest of the result. The words are
  -- the name under which the article introduced the function.
  let r2 ← match r2 with
    | .w w :: r =>
      let ws := r.takeWhile fun c => match c with | .w v => v != w!"and" | _ => false
      match (if w == w!"with" then r.drop ws.length else []) with
      | .m ts :: rest =>
        match Math.parseFormula ts with
        | some (.chain (.id x) [(.eq, .app (.id y) args)]) =>
          let keys := args.filterMap fun a => match a with | .id k => some k | _ => none
          if x != y || keys.length != args.length || args.isEmpty then pure r2 else
          match ← lookupGlob x with
          | some (gi, _) =>
            let words := (wordsOf ws).map Grammar.lower
            let known := ((st.named ++ st.ops).filter (·.2 == gi)).map (·.1)
            if !words.isEmpty && !known.contains words then
              fail E.finding (w!"the words before $" ++ x ++ w!"=" ++ x ++ w!"(…)$ are the name under which the article introduced " ++ x ++
                w!" (We write $" ++ x ++ w!"(C)$ for the maximal correlation of a copula $C$.); without them, write: with $" ++ x ++ w!"=" ++ x ++ w!"(…)$")
            modify fun st => { st with abbrevs := (st.curEnv, x, keys) :: st.abbrevs }
            pure rest
          | none => pure r2
        | _ => pure r2
      | _ => pure r2
    | _ => pure r2
  -- `a copula $C$ with $\rho(C)=0$ [and $\beta(C)=0$]`: conditions on the variable
  -- (a letter that names nothing here: no variable of the scope, of the result or of the
  -- running text, no definition, not the noun's own variable)
  let stC ← get
  let fresh (v : Codes) : Bool := (Elab.lookupLocal outer v).isNone &&
    !(stC.envBinders.any (·.name == v)) && !(stC.fixed.any (·.2.name == v)) &&
    !(stC.globs.zipIdx.any fun (g, i) => g.key == v && Elab.visibleIn stC i) &&
    !(np.any fun c => match c with | .m [.id u] => u == v | _ => false)
  let (conds, r2) := match r2 with
    | .w w :: r => if w == w!"with" then condsOf fresh 4 r [] else ([], r2)
    | _ => ([], r2)
  -- (`a sequence $(a_n)$ such that $a_n\le a_{n+1}$ for all $n$`)
  let (conds, r2) := match conds, r2 with
    | [], .w w :: .w t :: r@(.m _ :: .w f :: _) =>
      if w == w!"such" && t == w!"that" && f == w!"for" then condsOf fresh 4 r [] else (conds, r2)
    | _, _ => (conds, r2)
  if !r2.isEmpty then fail E.noun (((wordsOf np).intersperse [32]).flatten)
  let (name, member) ← match var with
    | some ts => do let (v, d) ← varChunk ts outer; pure (v, d)
    | none => pure ([], none)
  -- (an object of a noun with a complement: adjectives relative to it, `complements`)
  if !name.isEmpty then
    if let some ts := complementOf np then
      if V.nouns.any (fun n => n.arg.isSome && n.ty == ty) then
        modify fun st => { st with complements := (st.curEnv, name, ts) :: st.complements.filter (·.2.1 != name) }
  -- (a sequence: its terms are written `a_n`, also in its conditions)
  if (← get).pendingSeq && !name.isEmpty then
    modify fun st => { st with infSeqs := (st.curEnv, name) :: st.infSeqs.filter (·.2 != name), pendingSeq := false }
  let memberPred ← match member with
    | some (t, p) => if t == ty then pure p.toList else fail E.type
    | none => pure []
  if !conds.isEmpty && name.isEmpty then fail E.unsupported
  -- (a condition may use the variables bound before: `let $\varphi$ be … with
  -- $N\varphi=F$`; inside the predicate they are one binder further out)
  let condPreds ← conds.mapM fun φ => do
    let (p, pty) ← Elab.term 100000 ([(name, ty)] ++ (if outer.isEmpty then [] else [([], ty)]) ++ outer) none φ
    if pty != .prop then fail E.type
    -- (the members of a class: the condition is meaningful for the object, and holds)
    let p := if (← get).strongConds then Tm.mkAnd (Tm.defined p) p else p
    pure (Tm.lam ty .tt p)
  -- (a noun that says nothing beyond its type, `real number`, adds no condition)
  let all := ((preds ++ pms ++ qms ++ memberPred ++ notionPreds ++ condPreds).filter
    (· != Tm.lam ty .tt .tt)).eraseDups
  pure ⟨name, ty, conjPreds ty all⟩

/-- `set of subgroups $F$ of $G$`, `set of finite subsets $F$ of $\mathbb{R}$` (`family`,
`collection`): the phrase of one of its elements, the plural noun in the singular. -/
def setOfElems (V : Vocab) (np : List Chunk) : Option (List Chunk) := do
  let rest ← Grammar.kw [w!"set", w!"of"] np
  let words := rest.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
  -- (the longest plural noun among the words before the variable, the latest start)
  let cands := V.nouns.filterMap fun n =>
    if n.plural == n.sing || n.plural.isEmpty || !(n.plural.all fun i => match i with | .w _ => true | _ => false) then none else
    (List.range words.length).reverse.findSome? fun i =>
      match matchPhrase n.plural (words.drop i) with
      | some (none, []) => some (i, n)
      | _ => none
  let (i, n) ← cands.foldl (fun (best : Option (Nat × Noun)) c => match best with
    | some b => if c.1 < b.1 then some c else some b
    | none => some c) none
  some (rest.take i ++ n.sing.filterMap (fun it => match it with | .w w => some (Chunk.w w) | _ => none) ++ rest.drop words.length)

/-- `vertices of $G$ of odd degree`, `primes less than $n$`: the noun phrase of one of the
objects, its plural noun in the singular (the earliest plural noun of the vocabulary, the
longest there). -/
def singularNP (V : Vocab) (cs : List Chunk) : Option (List Chunk) := do
  let isWords (p : Phrase) : Bool := !p.isEmpty && p.all fun i => match i with | .w _ => true | _ => false
  let cands := V.nouns.filterMap fun n =>
    if n.plural == n.sing || !isWords n.plural || !isWords n.sing then none else
    (List.range cs.length).findSome? fun i =>
      match matchPhrase n.plural (cs.drop i) with
      | some (none, r) => some (i, cs.length - i - r.length, n)
      | _ => none
  let (i, len, n) ← cands.foldl (fun (best : Option (Nat × Nat × Noun)) c => match best with
    | some b => if c.1 < b.1 || (c.1 == b.1 && c.2.1 > b.2.1) then some c else some b
    | none => some c) none
  -- (the words before it are adjectives: no formula among them)
  if (cs.take i).any (fun c => match c with | .w _ | .p 45 => false | _ => true) then none
  some (cs.take i ++ n.sing.filterMap (fun it => match it with | .w w => some (Chunk.w w) | _ => none) ++ cs.drop (i + len))

/-- `sequence of dense open subsets of $X$ $(U_n)$`: the noun phrase of each term, in the singular
and without a variable (`dense open subset of $X$`), and the sequence's variable. -/
def seqOfElems (V : Vocab) (np : List Chunk) : Option (List Chunk × List MTok × List Chunk) := do
  -- (the variable after `sequence`, `sequence $(x_n)$ of points of $X$`: as at the end)
  let np := match np with
    | .w s :: .m vts :: .w o :: r =>
      if s != w!"sequence" || o != w!"of" || r.isEmpty then np else
      let ws := r.takeWhile fun c => match c with
        | .w w => w != w!"with" && w != w!"such"
        | .p 45 => true
        | _ => false
      -- (after the words, before the complement's preposition: `points $(x_n)$ of $X$`)
      let k := match ws.getLast?, r[ws.length]? with
        | some (.w p), some (.m _) => if [w!"of", w!"in", w!"over", w!"on"].contains p then ws.length - 1 else ws.length
        | _, _ => ws.length
      .w s :: .w o :: r.take k ++ [.m vts] ++ r.drop k
    | _ => np
  let rest ← Grammar.kw [w!"sequence", w!"of"] np
  -- (the conditions, after `with` or `such that`)
  let ci := rest.findIdx? fun c => match c with | .w w => w == w!"with" || w == w!"such" | _ => false
  let (rest, conds) := match ci with
    | some i => (rest.take i, ((Grammar.kw [w!"with"] (rest.drop i) <|> Grammar.kw [w!"such", w!"that"] (rest.drop i))).getD [])
    | none => (rest, [])
  if ci.isSome && conds.isEmpty then none
  let words := rest.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
  -- (the variable after the words, before a complement, or at the end)
  let (vts, rest) ← match rest.drop words.length with
    | .m vts :: after => some (vts, words ++ after)
    | _ => match rest.getLast? with
      | some (.m vts) => some (vts, rest.dropLast)
      | _ => none
  let cands := V.nouns.filterMap fun n =>
    if n.plural == n.sing || n.plural.isEmpty || !(n.plural.all fun i => match i with | .w _ => true | _ => false) then none else
    (List.range words.length).reverse.findSome? fun i =>
      match matchPhrase n.plural (words.drop i) with
      | some (none, []) => some (i, n)
      | _ => none
  let (i, n) ← cands.foldl (fun (best : Option (Nat × Noun)) c => match best with
    | some b => if c.1 < b.1 then some c else some b
    | none => some c) none
  some (rest.take i ++ n.sing.filterMap (fun it => match it with | .w w => some (Chunk.w w) | _ => none) ++ rest.drop words.length, vts, conds)

/-- The type of the formula `ts`, where it names a category: a letter bound as one, a category
that the vocabulary builds (`\mathrm{Kar}(C)`), or one that it names. -/
def categoryOf (ts : List MTok) (outer : Scope) : M Ty := do
  let some mt := Math.parseFormula ts | fail E.unsupported
  let (ty, p) ← domainOf false mt outer
  if p.isSome then fail E.type
  let V := (← get).vocab
  let cat ← Elab.categoryClasses
  let ok : Bool ← match ty with
    | .tvar k => do
      let cs ← Elab.classesOf k
      pure (!cat.isEmpty && cat.all fun c => V.givesClass cs (V.classAt c ty))
    | .tcon k | .tapp (.tcon k) _ => pure (Elab.isCategorySort V cat k)
    | _ => pure false
  if !ok then fail E.type
  pure ty

/-- `an object of $C$` with its variable (`object of $C$ $X$`, `object $X$ of $C$`): the variable
and the category. -/
def objectPhrase? (np : List Chunk) : Option (Codes × List MTok) :=
  let isObj (w o : Codes) : Bool := (w == w!"object" || w == w!"objects") && o == w!"of"
  match np with
  | [.w w, .w o, .m c, .m v] | [.w w, .m v, .w o, .m c] => if isObj w o then (varName v).map (·, c) else none
  | [.w w, .w o, .m c] => if isObj w o then some ([], c) else none
  | _ => none

/-- `a morphism from $X$ to $Y$ in $C$`, `a morphism $f\colon X\to Y$ in $C$`: the phrase without
`in $C$`, and the category. Only where the ends are named, which say the category already. -/
def morphismIn? (np : List Chunk) : Option (List Chunk × List MTok) :=
  let ends : Bool := np.any fun c => match c with
    | .w w => w == w!"from"
    | .m ts => (Math.parseSig ts).isSome
    | _ => false
  let kinds := [w!"morphism", w!"morphisms", w!"isomorphism", w!"isomorphisms", w!"monomorphism",
    w!"monomorphisms", w!"epimorphism", w!"epimorphisms"]
  if !ends || !np.any (fun (c : Chunk) => match c with | .w w => kinds.contains w | _ => false) then none else
  (List.range np.length).findSome? fun i => match (np[i]? : Option Chunk), (np[i + 1]? : Option Chunk) with
    | some (.w p), some (.m c) => if p == w!"in" && i > 0 then some (np.take i ++ np.drop (i + 2), c) else none
    | _, _ => none

/-- `nounPhrase1Core`; and where words stand between the noun and its variable that are a
modifier of the noun (`an integer coprime $a$ to $n$`, as `Let $a$ be an integer coprime to
$n$` is read: the variable is put before the last preposition), the phrase with the
variable further left, after the noun. -/
def nounPhrase1 (np : List Chunk) (outer : Scope := []) : M BindInfo := do
  let st0 ← get
  -- (`$a\in R$ be a unit`, which the grammar reads as `unit element $a$ of $R$`, where that
  -- is not read: a noun of the vocabulary with the variable's domain, `unit $a\in R$`)
  let V0 := st0.vocab
  let asNoun : Option (List Chunk) := match np with
    | .w n :: .w e :: .m [.id v] :: .w o :: .m x :: rest =>
      let isNoun := V0.nouns.any fun nn => nn.sing == [.w n]
      let both := V0.nouns.any fun nn => nn.sing == [.w n, .w e]
      -- (an adjective of the same objects as well, `idempotent element`, is read so)
      let adj := V0.mods.any fun m => m.prenominal && m.phrase == [.w n] &&
        V0.nouns.any fun nn => nn.sing == [.w n] && nn.ty == m.ty
      if isNoun && !both && !adj && o == w!"of" && (e == w!"element" || e == w!"subset") then
        some (.w n :: .m ([.id v, .cmd (if e == w!"element" then w!"in" else w!"subseteq")] ++ x) :: rest)
      else none
    | _ => none
  tryCatch (nounPhrase1Core np outer) fun e => do
    -- (`an object $X$ of $C$`, of a category: as `$X\in C$`)
    if let some (v, c) := objectPhrase? np then
      set st0
      if let some ty ← tryCatch (some <$> categoryOf c outer) (fun _ => pure none) then return ⟨v, ty, none⟩
      set st0
    -- (a set of pairs of objects of a noun, `a set $T$ of pairs of subsets of $V$`: both
    -- components of each of its elements are one)
    if let some rest := Grammar.kw [w!"set", w!"of", w!"pairs", w!"of"] np <|>
        Grammar.kw [w!"set", w!"of", w!"ordered", w!"pairs", w!"of"] np then
      if let some np' := setOfElems V0 ([Chunk.w w!"set", Chunk.w w!"of"] ++ rest) then
        set st0
        if let some b ← tryCatch (some <$> nounPhrase1Core np' outer) (fun _ => pure none) then
          let sty : Ty := .fn b.ty (.fn b.ty .prop)
          let each (i : Nat) : Tm := match b.pred with
            | some p => Notation.headBeta 4 (.app (shift 3 0 p) (.loc i))
            | none => .tt
          -- (a noun that says nothing of its objects, `real numbers`: no condition)
          let cond := Tm.mkAnd (each 1) (each 0)
          if cond == .tt then return ⟨b.name, sty, none⟩
          return ⟨b.name, sty, some (.lam sty .tt (.all b.ty (.all b.ty
            (.imp (.app (.app (.loc 2) (.loc 1)) (.loc 0)) cond))))⟩
        set st0
    -- (a set of objects of a noun: each of its elements is one)
    if let some np' := setOfElems V0 np then
      set st0
      if let some b ← tryCatch (some <$> nounPhrase1Core np' outer) (fun _ => pure none) then
        let sty : Ty := .fn b.ty .prop
        let each : Tm := match b.pred with
          | some p => .app (shift 2 0 p) (.loc 0)
          | none => .tt
        return ⟨b.name, sty, some (.lam sty .tt (.all b.ty (.imp (.app (.loc 1) (.loc 0)) each)))⟩
      set st0
    -- (`a finite $A$-module $M$`, `a $K$-vector space`: `a finite module $M$ over $A$`, for a
    -- noun with a complement after `over`; `complete and separable metric space`: adjectives
    -- joined by `and`)
    let overNoun (ws : List Chunk) : Bool := V0.nouns.any fun n =>
      (match n.arg with | some (ps, _, _) => ps.contains w!"over" | none => false) &&
      (match matchPhrase n.sing ws with | some (none, _) => true | _ => false)
    let hyphened : Option (List Chunk) := (List.range np.length).findSome? fun i =>
      match (np[i]? : Option Chunk), (np[i + 1]? : Option Chunk) with
      | some (Chunk.m x), some (Chunk.p 45) =>
        let rest := np.drop (i + 2)
        if !overNoun rest then none else
        let j := (rest.findIdx? fun c => match c with | .m _ => true | _ => false).getD rest.length
        -- (after the noun's variable, or after its words)
        let k := if j < rest.length then j + 1 else rest.length
        some (np.take i ++ rest.take k ++ [.w w!"over", .m x] ++ rest.drop k)
      | _, _ => none
    let noAnd : Option (List Chunk) :=
      let lead := np.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
      if lead.any (fun (c : Chunk) => match c with | .w w => w == w!"and" | _ => false) && !(lead.take 1).any (fun (c : Chunk) => match c with | .w w => w == w!"and" | _ => false) then
        some (lead.filter (fun c => !(fun (c : Chunk) => match c with | .w w => w == w!"and" | _ => false) c) ++ np.drop lead.length) else none
    for alt in [hyphened, noAnd, hyphened.bind fun h =>
        let lead := h.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
        if lead.any (fun (c : Chunk) => match c with | .w w => w == w!"and" | _ => false) then some (lead.filter (fun c => !(fun (c : Chunk) => match c with | .w w => w == w!"and" | _ => false) c) ++ h.drop lead.length) else none] do
      if let some np' := alt then
        set st0
        if let some b ← tryCatch (some <$> nounPhrase1Core np' outer) (fun _ => pure none) then return b
        set st0
    if let some np' := asNoun then
      set st0
      if let some b ← tryCatch (some <$> nounPhrase1Core np' outer) (fun _ => pure none) then return b
      set st0
    if !(e.code == E.nounWords || e.code == E.noun) then throw e
    let k := (np.takeWhile fun c => match c with | .w _ => true | _ => false).length
    match np[k]? with
    | some (.m v) =>
      if k < 2 || !(match np[k + 1]? with | some (.w _) => true | _ => false) then throw e
      let rec tryAt : Nat → M BindInfo
        | 0 => throw e
        | j + 1 => do
          set st0
          tryCatch (nounPhrase1Core (np.take (j + 1) ++ [.m v] ++ (np.take k).drop (j + 1) ++ np.drop (k + 1)) outer)
            -- (read but for a letter that nothing defines: that letter, for the caller to bind)
            fun e' => if e'.code == E.undefined || e'.code == E.free then throw e' else tryAt j
      tryAt (k - 1)
    | _ => throw e

/-- Read a noun phrase (without its determiner). A plural noun with a sequence
(`positive integers $a_1,\ldots,a_n$`, `integers $a_1,\ldots,a_n\ge1$`) binds the
sequence `a`, each of whose terms `a_i`, for the integers `i` from the first index to the
last, is as the noun phrase says of a single variable. -/
def nounPhraseCore (np : List Chunk) (outer : Scope := []) : M BindInfo := do
  -- `Let $S$ be the set of [all] subgroups of $G$.`, `… the class of open subsets of $X$`: the
  -- set of the objects that the noun phrase describes (`x ∈ S` exactly for them)
  let setOf : Option (Codes × List Chunk) := match np with
    | .w t :: rest =>
      if t != w!"@the" then none else
      match rest.getLast? with
      | some (.m vts) =>
        (varName vts).bind fun v =>
          (Grammar.kw [w!"set", w!"of"] rest.dropLast <|> Grammar.kw [w!"class", w!"of"] rest.dropLast).map fun r =>
            (v, (Grammar.kw [w!"all"] r).getD r)
      | _ => none
    | _ => none
  if let some (v, members) := setOf then
    if !members.isEmpty && members.all (fun c => match c with | .p 44 | .p 46 => false | _ => true) then
      let b ← nounPhrase1 members outer
      -- (a variable of the members is named with its signature only, `the set of all injective
      -- maps $f\colon X\to Y$`: no letter of the result)
      if !b.name.isEmpty && !(members.any fun c => match c with | .m ts => (Math.parseSig ts).isSome | _ => false) then
        fail E.unsupported
      -- (a set of relations, of maps, of subsets is a set as one of elements is)
      Elab.ensureSetOf (.fn b.ty .prop)
      let p := b.pred.getD (.lam b.ty .tt .tt)
      -- (the members' predicate is stated under its own binder: under the set's binder, its
      -- argument and the member, the variables of `outer` are two further out)
      let body := Tm.all b.ty (.iff (.app (.loc 1) (.loc 0)) (.app (shift 2 1 p) (.loc 0)))
      return ⟨v, .fn b.ty .prop, some (Tm.lam (.fn b.ty .prop) .tt body)⟩
  -- (the sequence after the noun, or before its complement: `elements $x_1,\ldots,x_n$
  -- of $R$`)
  let seqAt (ts : List MTok) := (Grammar.seqBound ts).bind fun (list, bound) =>
    (Grammar.seqVars list).map fun (x, name, lo, hi) => (x, name, bound, lo, hi)
  let seq : Option (List Chunk × List Chunk × Codes × List MTok × List MTok × MT × MT) :=
    (match np.reverse with
      | .m ts :: rest => (seqAt ts).map fun (x, name, bound, lo, hi) => (rest.reverse, [], x, name, bound, lo, hi)
      | _ => none) <|>
    ((np.zipIdx.findSome? fun (c, i) => match c with
        | .m ts => if i == 0 then none else (seqAt ts).map fun r => (i, r)
        | _ => none).map fun (i, (x, name, bound, lo, hi)) => (np.take i, np.drop (i + 1), x, name, bound, lo, hi))
  -- `Let $N$ be the number of primes less than $n$.`, `the number of vertices of $G$ of odd
  -- degree` (where no notion of the vocabulary has these words): how many objects of the noun
  -- phrase (real numbers) there are, defined when they are finitely many (as `\#\{x : …\}`)
  let Vc := (← get).vocab
  let countOf : Option (Codes × List Chunk) := match np with
    | .w t :: .w n :: .w o :: rest =>
      if t != w!"@the" || n != w!"number" || o != w!"of" then none else
      match rest.getLast? with
      | some (.m vts) => (varName vts).bind fun v => (singularNP Vc rest.dropLast).map (v, ·)
      | _ => none
    | _ => none
  if let some (v, sing) := countOf then
    let st0 ← get
    match ← tryCatch (some <$> nounPhrase1 np outer) (fun e => do set st0; if e.code == E.noun then pure none else throw e) with
    | some b => return b
    | none =>
      let b ← nounPhrase1 sing outer
      if b.ty != .real || !b.name.isEmpty then fail E.unsupported
      let p := b.pred.getD (.lam .real .tt .tt)
      -- (the predicate's object, the dummy of its scope, is the counted object `y`)
      let set := Tm.lam .real .tt (.app (shift 3 1 p) (.loc 0))
      let body := Tm.eq (.loc 0) (.the .real (.app (.app (.prim .cardIs) set) (.loc 0)))
      return ⟨v, .real, some (Tm.lam .real .tt body)⟩
  match seq with
  | some (pre, post, x, name, bound, lo, hi) => do
    let b ← nounPhrase1 (pre ++ [.m (name ++ bound)] ++ post) outer
    -- (numbers, or elements of a structure of the vocabulary: `elements $x_1,\ldots,x_n$ of $R$`)
    if b.ty != .real && !Elab.isBase b.ty then fail E.unsupported
    let l ← closedBound lo outer
    let h ← closedBound hi outer
    modify fun st => { st with seqs := (x, lo, hi) :: st.seqs.filter (·.1 != x) }
    -- (the predicate is stated where the sequence is bound)
    pure ⟨x, .fn .real b.ty, some (seqPred 3 l h b.pred b.ty)⟩
  | none => do
    let b ← nounPhrase1 np outer
    modify fun st => { st with seqs := st.seqs.filter (·.1 != b.name) }
    pure b

/-- `nounPhraseCore`, and an adjective that the vocabulary has relative to a structure only. -/
def nounPhrase0 (np : List Chunk) (outer : Scope := []) : M BindInfo := do
  let st00 ← get
  tryCatch (nounPhraseCore np outer) fun e00 => do
  set st00
  -- `a closed subspace of $X$`, `a dense subset of $X$`: an adjective that the vocabulary has
  -- relative to a structure only (`closed in $X$`), relative to the noun's complement
  let V0 := (← get).vocab
  -- (the leading words of the noun phrase, before its complement `of $X$`)
  let k := (np.findIdx? fun c => match c with | .w w => w == w!"of" | _ => true).getD np.length
  -- (the noun's variable may come before the complement: `closed subspace $Y$ of $X$`)
  let comp : Option (List MTok) := match np.drop k with
    | .w o :: .m x :: _ => if o == w!"of" then some x else none
    | .m [.id _] :: .w o :: .m x :: _ => if o == w!"of" then some x else none
    | _ => none
  let rels : List (Nat × Modifier) := ((np.take k).zipIdx.filterMap fun (c, i) => match c with
    | .w a => (V0.mods.find? fun m => !m.prenominal && m.phrase == [.w a, .w w!"in", .v] &&
        !V0.mods.any (fun m' => m'.prenominal && m'.phrase == [.w a] && m'.ty == m.ty)).map (i, ·)
    | _ => none)
  if let some x := comp then
    if !rels.isEmpty && rels.length < k then
      let st0 ← get
      -- (`closed and bounded subset of $X$`: without the `and` of the adjectives)
      let rest := np.zipIdx.filterMap fun (c, i) => if rels.any (·.1 == i) then none else
        match c with
        | .w w => if w == w!"and" && i < k then none else some c
        | _ => some c
      let r ← tryCatch (do
          let b ← nounPhraseCore rest outer
          let some mx := Math.parseFormula x | fail E.unsupported
          let sc : Scope := [([], b.ty)] ++ (if outer.isEmpty then [] else [([], b.ty)]) ++ outer
          let (a, aty) ← Elab.term 100000 sc none mx
          let ps ← rels.mapM fun (_, m) => do
            if b.ty != m.ty || some aty != (Notation.slotTys 1 m.pred).head? then fail E.type
            pure (Tm.lam b.ty .tt (Notation.betaApply m.pred [a, .loc 0]))
          pure (some { b with pred := conjPreds b.ty (b.pred.toList ++ ps) })) fun _ => do set st0; pure none
      if let some b := r then return b
  throw e00

/-- `function differentiable on $(a,b)$ $f$`, `function $f$ differentiable on $(a,b)$`,
`set $A$ closed in $X$`: words after the noun, with the phrase of a preposition, read before it,
`differentiable function on $(a,b)$ $f$` (the variable after the phrase). -/
def postAdjForm (V : Vocab) (np : List Chunk) : Option (List Chunk) := do
  let isW (c : Chunk) : Bool := match c with | .w _ | .p 45 => true | _ => false
  let isVar (v : List MTok) : Bool := match v with | [.id _] | [.cmd _] => true | _ => Grammar.subName v
  -- (the noun of the vocabulary after the first words: the one that ends last, the longest)
  let cands : List (Nat × Nat) := (List.range np.length).flatMap fun i =>
    if !(np.take i).all isW then [] else
    V.nouns.filterMap fun n =>
      let ws := n.sing.filterMap fun p => match p with | .w x => some x | _ => none
      if ws.isEmpty || ws.length != n.sing.length then none
      else if ((np.drop i).take ws.length).map (fun c => match c with | .w x => some x | _ => none) == ws.map some then
        some (i, ws.length) else none
  let (i, k) ← cands.foldl (fun (acc : Option (Nat × Nat)) (c : Nat × Nat) => match acc with
    | some a => if c.1 + c.2 > a.1 + a.2 || (c.1 + c.2 == a.1 + a.2 && c.2 > a.2) then some c else some a
    | none => some c) none
  let after := np.drop (i + k)
  let (var, after) : Option (List MTok) × List Chunk := match after with
    | .m v :: rest => if isVar v then (some v, rest) else (none, after)
    | _ => (none, after)
  let preps := [w!"on", w!"at", w!"in", w!"over"]
  let adjs := after.takeWhile fun c => match c with
    | .w w => !(preps ++ [w!"with", w!"such", w!"that", w!"which", w!"of", w!"for", w!"whose", w!"where", w!"and"]).contains w
    | .p 45 => true
    | _ => false
  if adjs.isEmpty then none
  let rest := after.drop adjs.length
  -- (`function differentiable $v$ on $(a,b)$`: the variable before the preposition)
  let (var, rest) : Option (List MTok) × List Chunk := match var, rest with
    | none, .m v :: r@(.w _ :: _) => if isVar v then (some v, r) else (none, rest)
    | _, _ => (var, rest)
  let .w p :: .m d :: tail := rest | none
  if !preps.contains p then none
  let (var, tail) : Option (List MTok) × List Chunk := match var, tail with
    | none, .m v :: t => if isVar v then (some v, t) else (none, tail)
    | _, _ => (var, tail)
  let v ← var
  let noun := (np.drop i).take k
  some (np.take i ++ adjs ++ noun ++ [.w p, .m d, .m v] ++ tail)

/-- `subgroup of index $2$ in $G$` as `subgroup of $G$ of index $2$`, `element in $G$` as
`element of $G$`: readings of a noun phrase whose words have no complement, with an object after
`in` at its end, as the noun's complement (the variable after the words, `subgroup $H$ of index
$2$ in $G$`, or before `in`, `subgroup of finite index $H$ in $G$`, stays the variable). -/
def compInForms (np : List Chunk) : List (List Chunk) :=
  let lead := np.takeWhile fun c => match c with
    | .w w => ![w!"of", w!"with", w!"in", w!"on", w!"over", w!"at", w!"to", w!"from", w!"such", w!"that",
        w!"which", w!"whose", w!"satisfying", w!"where"].contains w
    | .p 45 => true
    | _ => false
  if lead.isEmpty || !(lead.any fun c => match c with | .w _ => true | _ => false) then [] else
  let rest := np.drop lead.length
  let (var, rest) : List Chunk × List Chunk := match rest with
    | .m [.id v] :: r => ([.m [.id v]], r)
    | _ => ([], rest)
  -- (a complement already, `subgroup of $G$ …`)
  let hasComp : Bool := match rest with
    | .w o :: .m _ :: _ => o == w!"of"
    | _ => false
  if hasComp then [] else
  match rest.reverse with
  | .m x :: .w i :: mid =>
    if i != w!"in" then [] else
    -- (no other `in` before it, and only words and formulas between)
    if mid.any (fun c => match c with | .w w => w == w!"in" || w == w!"such" || w == w!"that" || w == w!"which" | .p _ => true | _ => false) then [] else
    let first := lead ++ var ++ [.w w!"of", .m x] ++ mid.reverse
    let second : List (List Chunk) := match var, mid with
      | [], .m [.id v] :: m' => [lead ++ [.m [.id v], .w w!"of", .m x] ++ m'.reverse]
      | _, _ => []
    first :: second
  | _ => []

/-- A noun that the article defines for objects of a noun of the vocabulary (`St.objNouns`),
where the phrase has no complement after it, with the complement of its definition: `Let $B$
be a blob.` is `Let $B$ be a blob of $X$.`, of the `X` in force. The complement stands before
a variable that ends the phrase, as a binder has it. -/
def objNounComplement (tbl : List (List Codes × List Codes × Option (Codes × List MTok))) (np : List Chunk) : List Chunk :=
  if tbl.isEmpty then np else
  let plural (ws : List Codes) : List Codes := ws.dropLast ++ (ws.getLast?.map (· ++ [115])).toList
  let wordsAt (i n : Nat) : Option (List Codes) := ((np.drop i).take n).mapM fun c =>
    match c with | .w w => some w | _ => none
  let at_ (i : Nat) : Option (List Chunk) := tbl.findSome? fun (name, _, comp) => do
    let (p, ts) ← comp
    if !(wordsAt i name.length == some name || wordsAt i name.length == some (plural name)) then none
    let r := np.drop (i + name.length)
    if r.any (fun c => match c with | .w w => w == p | _ => false) then none
    match r with
    | [] => some (np.take (i + name.length) ++ [.w p, .m ts])
    | [.m v] => some (np.take (i + name.length) ++ [.w p, .m ts, .m v])
    | _ => none
  ((List.range np.length).findSome? at_).getD np

/-- A noun that the article defines for objects of a noun of the vocabulary (`St.objNouns`),
as its notion before that noun: `a blob $B$ of $X$` is `a blob subset $B$ of $X$`, and `blobs`
is `blob subsets`. The first such name among the words of the phrase, with the complement of
its definition where it has none (`objNounComplement`). -/
def objNounWords (tbl : List (List Codes × List Codes × Option (Codes × List MTok))) (np : List Chunk) : List Chunk :=
  if tbl.isEmpty then np else
  let np := objNounComplement tbl np
  let plural (ws : List Codes) : List Codes := ws.dropLast ++ (ws.getLast?.map (· ++ [115])).toList
  let wordsAt (i n : Nat) : Option (List Codes) := ((np.drop i).take n).mapM fun c =>
    match c with | .w w => some w | _ => none
  let at_ (i : Nat) : Option (List Chunk) := tbl.findSome? fun (name, head, _) =>
    let fits (nm : List Codes) : Bool :=
      wordsAt i nm.length == some nm &&
      -- (not where the words go on with the noun itself: `a blob subset`)
      wordsAt (i + nm.length) head.length != some head
    if fits name then some (np.take i ++ (name ++ head).map Chunk.w ++ np.drop (i + name.length))
    else if fits (plural name) then some (np.take i ++ (name ++ plural head).map Chunk.w ++ np.drop (i + name.length))
    else none
  ((List.range np.length).findSome? at_).getD np

/-- `a blob`, for a noun that the article defines for objects of a noun of the vocabulary
(`St.objNouns`): the words of its notion, `blob`. Other words as they are. -/
def objNounName (tbl : List (List Codes × List Codes × Option (Codes × List MTok))) (ws : List Codes) : List Codes :=
  match ws with
  | a :: nm => if (a == w!"a" || a == w!"an") && tbl.any (·.1 == nm) then nm else ws
  | [] => ws

/-- A functor or a map from the type `x` to the type `y` is named, letters of the scope or categories
of the vocabulary (`CategoryNames`): the entries about two types are read at the two. -/
def ensureEnds (sc : Scope) (x y : Codes) : M Unit := do
  let env : Scope := ((← get).envBinders.map fun (b : BindInfo) => (b.name, b.ty)).reverse
  let sort (n : Codes) : M (Option Ty) := do
    if let some t ← Elab.categorySort sc n then return some t
    match Elab.lookupLocal sc n <|> Elab.lookupLocal env n with
    | some (_, .kind k) => return some (.tvar k)
    | _ => return none
  let (some a, some b) := (← sort x, ← sort y) | return
  Elab.ensureMaps (.fn a b)

/-- `nounPhrase0`, and `a sequence of dense open subsets of $X$ $(U_n)$`: a function of the
natural numbers whose terms `U_n` are each as the noun phrase says (its values elsewhere are not
used). -/
def nounPhraseWith (np : List Chunk) (outer : Scope := []) : M BindInfo := do
  -- (the objects of a signature `$f\colon X\to Y$` that are of a sort of the vocabulary which no
  -- type of the article builds, schemes: the entries of one type at that sort, its morphisms
  -- among them, where a built class makes it a category; `Elab.ensureBuiltSort`)
  -- (a signature with a category of the vocabulary that the sentence names, `CategoryNames`: the
  -- entries about two types are read at its two ends)
  for c in np do
    if let .m [_, _, x, _, y] := c then
      let name : MTok → Codes := fun t => match t with | .id x => x | .cmd x => 92 :: x | _ => []
      if [x, y].any fun t => (Elab.categoryOfName (name t)).isSome then ensureEnds outer (name x) (name y)
  for c in np do
    if let .m [_, _, .id x, _, .id y] := c then
      for n in [x, y] do
        let st ← get
        let ty? : Option Ty := ((st.envBinders ++ st.fixed.map (·.2)).find? (·.name == n)).map (·.ty) <|>
          (Elab.lookupLocal outer n).map (·.2)
        if let some (.tcon k) := ty? then Elab.ensureBuiltSort (.tcon k)
        -- (and of a sort of one type of the article, cochain complexes in `C`)
        if let some t@(.tapp (.tcon _) (.tvar _)) := ty? then Elab.ensureBuiltSort t
  let st0 ← get
  -- `Let $p,q\colon R\to X$ be morphisms`: the grammar gives each letter its signature after
  -- the words and `map`, as for `be continuous`; where the words end with a plural noun of the
  -- vocabulary, that noun is the noun of each (`morphism $p\colon R\to X$`), not an adjective
  let np : List Chunk := match np.findIdx? (fun c => match c with | .m _ => true | _ => false) with
    | some k =>
      let pre := np.take k
      let ws := pre.dropLast
      match pre.getLast? with
      | some (.w m) =>
        if m != w!"map" || ws.isEmpty || !(ws.all fun c => match c with | .w _ | .p 45 => true | _ => false) then np else
        let isWords (p : Phrase) : Bool := !p.isEmpty && p.all fun i => match i with | .w _ => true | _ => false
        -- (the nouns written for every type too: those of maps between two types are read
        -- between these after the binder; only nouns whose plural ends with the last word)
        let last : Option Codes := match ws.getLast? with | some (.w w) => some w | _ => none
        let cands := (st0.vocab.nouns ++ st0.vocab.generic.nouns).filterMap fun n =>
          if (match n.plural.getLast? with | some (.w w) => some w | _ => none) != last then none else
          if n.plural == n.sing || !isWords n.plural || !isWords n.sing then none else
          (List.range ws.length).findSome? fun i =>
            match matchPhrase n.plural (ws.drop i) with
            | some (none, []) => some (i, n)
            | _ => none
        let best := cands.foldl (fun (b : Option (Nat × Noun)) c => match b with
          | some b => if c.1 < b.1 then some c else some b
          | none => some c) none
        match best with
        | some (i, n) => ws.take i ++ n.sing.filterMap (fun it => match it with | .w w => some (Chunk.w w) | _ => none) ++ np.drop k
        | none => np
      | _ => np
    | none => np
  -- a morphism with its source and target, `$f\colon X\to Y$` where `X` and `Y` are objects
  -- (letters that are no types of the article): the noun with the two as its complements,
  -- the guards of the indexed sort (`withsource $X$ withtarget $Y$`, words of the nouns of
  -- morphisms alone)
  -- (a letter of the signature: a Latin one, or a Greek one, `$\alpha\colon F\to G$`)
  let tokName (t : MTok) : Option Codes := match t with
    | .id n => some n
    | .cmd n => if Math.greekNames.contains n then some (92 :: n) else none
    | _ => none
  -- (not of a family of morphisms, `… indexed by $i\in I$`, which the family reads below)
  let family : Bool := (List.range np.length).any fun j =>
    match (np[j]? : Option Chunk), (np[j + 1]? : Option Chunk), (np[j + 2]? : Option Chunk) with
    | some (.w a), some (.w b), some (.m [.id _, .cmd c, _]) => a == w!"indexed" && b == w!"by" && c == w!"in"
    | _, _, _ => false
  let sigAt : Option (Nat × MTok × List MTok × List MTok) := (List.range np.length).findSome? fun k =>
    match (np[k]? : Option Chunk) with
    | some (.m [ft, c, xt, a, yt]) =>
      match tokName ft, tokName xt, tokName yt with
      | some _, some x, some y =>
        let colon := c == MTok.sym 58 || c == MTok.cmd w!"colon"
        let arrow := a == MTok.cmd w!"to" || a == MTok.cmd w!"rightarrow"
        -- (objects: variables of the article that are elements of a type of it)
        let isObj (n : Codes) : Bool :=
          ((st0.envBinders ++ st0.fixed.map (·.2)).any fun b => b.name == n && (match b.ty with | .tvar _ => true | _ => false)) ||
          (match Elab.lookupLocal outer n with | some (_, .tvar _) => true | _ => false)
        -- (or objects of a sort that is a category of the vocabulary, functors `F\colon C\to D`
        -- of whose sort the vocabulary has a noun with the guards: `$\alpha\colon F\to G$`)
        -- (or of a sort of the vocabulary that no type of the article builds, schemes)
        let guarded (t : Ty) : Bool := match t with
          | .tapp _ _ | .tcon _ => st0.vocab.nouns.any fun nn => match nn.arg with
            | some (ws, at_, _) => at_ == t && ws == [w!"withsource"]
            | none => false
          | _ => false
        let isSortObj (n : Codes) : Bool :=
          ((st0.envBinders ++ st0.fixed.map (·.2)).any fun b => b.name == n && guarded b.ty) ||
          (match Elab.lookupLocal outer n with | some (_, t) => guarded t | _ => false)
        if colon && arrow && !family && ((isObj x && isObj y) || (isSortObj x && isSortObj y)) then some (k, ft, [xt], [yt]) else none
      | _, _, _ => none
    -- (ends written as tensor products of objects, `$f\colon X\otimes Y\to Z$`: formulas of
    -- objects, `\otimes` and parentheses, of which one has `\otimes`; the guards take the
    -- formulas, `Elab.monoidalTensorTerm` reads them; not of a family of morphisms either)
    | some (.m (ft :: c :: rest)) =>
      let colon := c == MTok.sym 58 || c == MTok.cmd w!"colon"
      let isArrow (a : MTok) : Bool := a == MTok.cmd w!"to" || a == MTok.cmd w!"rightarrow"
      match tokName ft, rest.findIdx? isArrow with
      | some _, some i =>
        let xs := rest.take i
        let ys := rest.drop (i + 1)
        let isObj (n : Codes) : Bool :=
          ((st0.envBinders ++ st0.fixed.map (·.2)).any fun b => b.name == n && (match b.ty with | .tvar _ => true | _ => false)) ||
          (match Elab.lookupLocal outer n with | some (_, .tvar _) => true | _ => false)
        let tokOk (t : MTok) : Bool := match t with
          | .id n => isObj n
          | .cmd n => n == w!"otimes"
          | .sym s => s == 40 || s == 41
          | _ => false
        if colon && !family && !xs.isEmpty && !ys.isEmpty && (xs ++ ys).contains (MTok.cmd w!"otimes") &&
            !ys.any isArrow && (xs ++ ys).all tokOk then some (k, ft, xs, ys) else none
      | _, _ => none
    | _ => none
  if let some (k, ft, xt, yt) := sigAt then
    let plain := np.take k ++ [Chunk.m [ft]] ++ np.drop (k + 1)
    -- (`a monomorphism $f\colon X\to Y$`: a morphism from `X` to `Y`, of which the noun is said;
    -- not where a noun with the guards has the words, `a natural isomorphism $\alpha\colon F\to G$`)
    let kinds := [w!"monomorphism", w!"epimorphism", w!"isomorphism"]
    let words : List Codes := plain.filterMap fun (c : Chunk) => match c with
      | .w w => if w == w!"a" || w == w!"an" then none else some w
      | _ => none
    let phraseWords (p : Phrase) : List Codes := p.filterMap fun i => match i with | .w w => some w | _ => none
    let guardedNoun : Bool := st0.vocab.nouns.any fun nn =>
      (nn.arg.map (·.1)) == some [w!"withsource"] && (phraseWords nn.sing == words || phraseWords nn.plural == words)
    -- (a noun of the morphisms of a sort of the vocabulary that no type of the article builds,
    -- `a closed immersion $f\colon X\to Y$` of schemes: a morphism from `X` to `Y`, of which the
    -- noun is said)
    let fixedNoun : Bool := !guardedNoun && st0.vocab.nouns.any fun nn =>
      nn.arg.isNone && phraseWords nn.sing == words && (match nn.ty with | .tapp (.tcon _) (.tcon _) => true | _ => false)
    let special := fixedNoun || (!guardedNoun && plain.any fun (c : Chunk) => match c with | .w w => kinds.contains w | _ => false)
    let asMorphism := if guardedNoun then plain
      else if fixedNoun then (plain.filter fun (c : Chunk) => match c with
        | .w w => w == w!"a" || w == w!"an" | _ => false) ++ [Chunk.w w!"morphism", Chunk.m [ft]]
      else plain.map fun (c : Chunk) => match c with
        | .w w => if kinds.contains w then Chunk.w w!"morphism" else c
        | _ => c
    let b ← nounPhrase1 (asMorphism ++ [Chunk.w w!"withsource", .m xt, .w w!"withtarget", .m yt]) outer
    if !special then return b
    -- (the noun of the morphism's own sort: of two categories, both have a noun `isomorphism`)
    modify fun st => { st with subjTyPreset := some b.ty }
    let b2 ← tryCatch (nounPhrase1 plain outer) fun e => do
      modify fun st => { st with subjTyPreset := none }
      throw e
    let pred : Option Tm := match b.pred, b2.pred with
      | some p, some q => some (.lam b.ty .tt (Tm.mkAnd (Notation.headBeta 4 (.app (shift 1 0 p) (.loc 0))) (Notation.headBeta 4 (.app (shift 1 0 q) (.loc 0)))))
      | some p, none => some p
      | none, q => q
    return ⟨b.name, b.ty, pred⟩
  -- a relation between the elements of two types of the article (`Let $R$ be a relation from
  -- $X$ to $Y$.`): a map of the elements of `X` into the subsets of `Y`, `$R(x,y)$`; the
  -- words about families of subsets and about relations between two types are read of it
  let relAt : Option (Codes × Codes × Codes) :=
    match np.filter (fun (c : Chunk) => match c with | .w w => w != w!"a" && w != w!"an" | _ => true) with
    -- (the grammar writes `$R$ from $X$ to $Y$` as the signature `$R\colon X\to Y$`)
    | [.w rl, .m [.id r, c, .id x, a, .id y]] =>
      if rl == w!"relation" && (c == MTok.sym 58 || c == MTok.cmd w!"colon") &&
          (a == MTok.cmd w!"to" || a == MTok.cmd w!"rightarrow") then some (r, x, y) else none
    | _ => none
  if let some (r, x, y) := relAt then
    let typeNamed (nm : Codes) : Option Nat :=
      ((st0.envBinders ++ st0.fixed.map (·.2)).findSome? fun b =>
        match b.ty with | .kind n => if b.name == nm then some n else none | _ => none) <|>
      (st0.tyVars.zipIdx.filter fun e => e.1.1 == nm).getLast?.map (·.2)
    if let (some a, some b) := (typeNamed x, typeNamed y) then
      let rty : Ty := .fn (.tvar a) (.fn (.tvar b) .prop)
      Elab.ensureMaps rty
      return ⟨r, rty, none⟩
  -- a set of maps between two types of the article (`Let $F$ be a set of maps from $X$ to
  -- $Y$.`): a set of elements of the type of the maps, of which the words about sets of maps
  -- (the entries of two types, read between these two from here on) are said
  let mapSetAt : Option (Codes × Codes × Codes) :=
    match np.filter (fun (c : Chunk) => match c with | .w w => w != w!"a" && w != w!"an" | _ => true) with
    | [.w s, .w o, .w m, .m [.id f], .w fr, .m [.id x], .w to, .m [.id y]] =>
      if s == w!"set" && o == w!"of" && (m == w!"maps" || m == w!"functions") && fr == w!"from" && to == w!"to"
      then some (f, x, y) else none
    | _ => none
  if let some (f, x, y) := mapSetAt then
    let typeNamed (nm : Codes) : Option Nat :=
      ((st0.envBinders ++ st0.fixed.map (·.2)).findSome? fun b =>
        match b.ty with | .kind n => if b.name == nm then some n else none | _ => none) <|>
      (st0.tyVars.zipIdx.filter fun e => e.1.1 == nm).getLast?.map (·.2)
    let some a := typeNamed x | fail E.finding (w!"the maps of a set of maps are between types that the article binds: " ++ x)
    -- (into the real numbers, `a set of maps from $X$ to $\mathbb{R}$`: a set of real functions
    -- on the type, of which the entries of the one type about such sets are read)
    let some b := (if y == w!"\\mathbb{R}" then some Ty.real else (typeNamed y).map Ty.tvar)
      | fail E.finding (w!"the maps of a set of maps are between types that the article binds: " ++ y)
    let mty : Ty := .fn (.tvar a) b
    Elab.ensureMaps mty
    return ⟨f, .fn mty .prop, none⟩
  -- a family of sets with a structure of their own (`Let $(M_i)_{i\in I}$ be a family of additive
  -- commutative monoids`, which `Notation.familyVars` writes `… indexed by $I$`): one type, the
  -- disjoint union of the family, bound over the type of the indices by the noun of types whose
  -- plural is `fibred` and these words, as `Let $M$ be a fibred additive commutative monoid over
  -- $I$`. Read only where the vocabulary has that noun; the words were no noun before.
  let famWords : List Codes := (np.filterMap fun (c : Chunk) => match c with
    | .w w => if w == w!"a" || w == w!"an" then none else some w
    | .p 45 => some w!"-"
    | _ => none)
  let famLetters : Option (List Codes) := (np.filter fun (c : Chunk) => match c with | .w _ | .p 45 => false | _ => true).mapM fun c =>
    match c with | .m [.id v] => some v | _ => none
  if famWords.take 2 == [w!"set", w!"of"] && (famWords.drop (famWords.length - 2)) == [w!"indexed", w!"by"] then
    if let some [u, v] := famLetters then
      let isTy (k : Codes) : Bool := (match Elab.lookupLocal outer k with | some (_, .kind _) => true | _ => false) ||
        ((st0.envBinders ++ st0.fixed.map (·.2)).any fun b => b.name == k && (match b.ty with | .kind _ => true | _ => false))
      let pair : Option (Codes × Codes) := match isTy u, isTy v with
        | false, true => some (u, v)
        | true, false => some (v, u)
        | _, _ => none
      if let some (a, ix) := pair then
        let pl : Phrase := PItem.w w!"fibred" :: ((famWords.drop 2).take (famWords.length - 4)).map PItem.w
        if let some n := st0.vocab.generic.kinds.find? fun n => n.arg.isSome && n.plural == pl then
          let sing : List Chunk := n.sing.filterMap fun it => match it with
            | .w w => some (if w == w!"-" then Chunk.p 45 else Chunk.w w)
            | _ => none
          if let some b ← kindPhrase? (sing ++ [.m [.id a], .w w!"over", .m [.id ix]]) false outer then return b
  -- a family of objects of a noun indexed by the elements of a set of the article (`Let
  -- $(A_i)_{i\in I}$ be a family of open subsets of $X$`, which `Notation.familyVars` writes
  -- `… indexed by $I$`): a map of the indices whose every value is such an object
  -- (only a `set of` objects, as `family of` is read, is indexed: `a square matrix over $R$
  -- indexed by $I$` is a matrix)
  let isSetOf : Bool := (List.range np.length).any fun j => match (np[j]? : Option Chunk), (np[j + 1]? : Option Chunk) with
    | some (.w a), some (.w b) => a == w!"set" && b == w!"of"
    | _, _ => false
  -- (the name of a type in a formula: a letter, or the name of an index set that the reading
  -- has bound for a size, `\@I…` of `Notation.matrixSize` and `Notation.matrixRect`)
  let tyNameOf : List MTok → Option Codes
    | [.id x] => some x
    | [.cmd n] => if n.head? == some 64 then some (92 :: n) else none
    | _ => none
  let idxAt : Option (Nat × Codes) := if !isSetOf then none else (List.range np.length).findSome? fun k =>
    match (np[k]? : Option Chunk), (np[k + 1]? : Option Chunk), (np[k + 2]? : Option Chunk) with
    | some (.w a), some (.w b), some (.m ixs) => if a == w!"indexed" && b == w!"by" then (tyNameOf ixs).map fun ix => (k, ix) else none
    | _, _, _ => none
  -- a family of morphisms with their ends (`Let $(f_i\colon X\to Y_i)_{i\in I}$ be a family of
  -- morphisms`, which `Notation.familyVars` writes `Let $f$ be a family of morphisms from $X$ to
  -- $Y(i)$ indexed by $i\in I$`, as one may also write it): a map of the indices into the
  -- morphisms whose value at each index `i` is a morphism from the source to the target, both
  -- read with `i` bound to that index. Only of a noun whose complements are the guards of an
  -- indexed sort (`morphism`); other words are read as before.
  -- (the grammar writes `$f$ … from $X$ to $Y(i)$` as the signature `$f\colon X\to Y(i)$`)
  let sigFam : Option (Nat × Codes × Codes × List MTok × List MTok × List Chunk) := if !isSetOf then none else do
    let k ← (List.range np.length).find? fun k =>
      match (np[k]? : Option Chunk), (np[k + 1]? : Option Chunk), (np[k + 2]? : Option Chunk) with
      | some (.w a), some (.w b), some (.m [.id _, .cmd c, _]) => a == w!"indexed" && b == w!"by" && c == w!"in"
      | _, _, _ => false
    let (i, ixt) ← match (np[k + 2]? : Option Chunk) with
      | some (.m [.id i, _, ixt]) => some (i, ixt)
      | _ => none
    let ix ← tyNameOf [ixt]
    let isTo (t : MTok) : Bool := t == .cmd w!"to" || t == .cmd w!"rightarrow"
    -- (the ends: `from $X$ to $Y(i)$` before `indexed by`, or a signature)
    let fromTo : Option (List MTok × List MTok) :=
      match (np[k - 4]? : Option Chunk), (np[k - 3]? : Option Chunk), (np[k - 2]? : Option Chunk), (np[k - 1]? : Option Chunk) with
      | some (.w fr), some (.m xs), some (.w to), some (.m ys) =>
        if k ≥ 4 && fr == w!"from" && to == w!"to" then some (xs, ys) else none
      | _, _, _, _ => none
    match fromTo with
    | some (xs, ys) => some (k - 4, i, ix, xs, ys, np.take (k - 4) ++ np.drop (k + 3))
    | none =>
      let sg ← (List.range np.length).find? fun j => match (np[j]? : Option Chunk) with
        | some (.m (_ :: c :: rest)) => (c == .sym 58 || c == .cmd w!"colon") && rest.any isTo
        | _ => false
      let (ft, xs, ys) ← match (np[sg]? : Option Chunk) with
        | some (.m (ft :: _ :: rest)) =>
          let xs := rest.takeWhile (fun t => !isTo t)
          let ys := rest.drop (xs.length + 1)
          if xs.isEmpty || ys.isEmpty then none else some (ft, xs, ys)
        | _ => none
      let npS := np.set sg (Chunk.m [ft])
      some (k, i, ix, xs, ys, npS.take k ++ npS.drop (k + 3))
  if let some (_, i, ix, xs, ys, np2) := sigFam then
    let j := (List.range np2.length).find? fun j => match (np2[j]? : Option Chunk), (np2[j + 1]? : Option Chunk) with
      | some (Chunk.w a), some (Chunk.w b) => a == w!"set" && b == w!"of"
      | _, _ => false
    let pre := match j with
      | some j => (np2.take j).filter (fun (c : Chunk) => match c with | .w w => w != w!"a" && w != w!"an" | _ => true)
      | none => []
    let np1? := setOfElems st0.vocab (match j with | some j => np2.drop j | none => np2)
    let guarded : Bool := match np1? with
      | some np1 => st0.vocab.nouns.any fun nn => (nn.arg.map (·.1)) == some [w!"withsource"] &&
          some (nn.sing.filterMap fun it => match it with | .w w => some w | _ => none) ==
            (np1.take nn.sing.length).mapM (fun (c : Chunk) => match c with | .w w => some w | _ => none)
      | none => false
    if let some np1 := np1? then
      if pre.isEmpty && guarded then
        let inScope : Option Nat := (st0.envBinders ++ st0.fixed.map (·.2)).findSome? fun b =>
          match b.ty with | .kind n => if b.name == ix then some n else none | _ => none
        let lastNamed : Option Nat := (st0.tyVars.zipIdx.filter fun e => e.1.1 == ix).getLast?.map (·.2)
        let some n := inScope <|> lastNamed | fail E.finding (w!"the indices of a family are the elements of a set that the article binds (Let $I$ be a set): " ++ ix)
        let ity : Ty := .tvar n
        let b ← nounPhrase1 (np1 ++ [Chunk.w w!"withsource", .m xs, .w w!"withtarget", .m ys]) ((i, ity) :: outer)
        let bad := w!"a family of morphisms is written $(f_i\\colon X\\to Y_i)_{i\\in I}$, with objects as its source and target"
        let .tapp _ cat := b.ty | fail E.finding bad
        let some p := b.pred | fail E.finding bad
        -- (the words of the vocabulary about families of the category's objects and morphisms are
        -- read of the indices and the category from here on)
        Elab.ensureMaps (.fn ity cat)
        let fty : Ty := .fn ity b.ty
        -- (`p` is read in the scope of the morphism's own variable, then the index, then the
        -- variables outside; the condition on each member is read in the scope of the index, the
        -- family, the family's own variable, then the same variables outside. The morphism's own
        -- variable is not in its ends.)
        if shift 1 0 (Tm.subst (.num 0) 0 p) != p then fail E.finding bad
        let p' : Tm := Tm.subst (.loc 1) 0 (shift 2 2 p)
        let each : Tm := .all ity (Notation.headBeta 4 (.app p' (.app (.loc 1) (.loc 0))))
        return ⟨b.name, fty, some (.lam fty .tt each)⟩
  if let some (k, ix) := idxAt then
    -- (the type of that name that the sentence has in scope: an earlier result may have bound
    -- the same letter with other structures)
    let inScope : Option Nat := (st0.envBinders ++ st0.fixed.map (·.2)).findSome? fun b =>
      match b.ty with | .kind n => if b.name == ix then some n else none | _ => none
    let lastNamed : Option Nat := (st0.tyVars.zipIdx.filter fun e => e.1.1 == ix).getLast?.map (·.2)
    let some n := inScope <|> lastNamed | fail E.finding (w!"the indices of a family are the elements of a set that the article binds (Let $I$ be a set): " ++ ix)
    let np' := np.take k ++ np.drop (k + 3)
    -- (adjectives of the family before its noun: `a locally finite family of closed subsets`)
    let j := (List.range np'.length).find? fun j => match (np'[j]? : Option Chunk), (np'[j + 1]? : Option Chunk) with
      | some (Chunk.w a), some (Chunk.w b) => a == w!"set" && b == w!"of"
      | _, _ => false
    let (pre, np') := match j with
      | some j => ((np'.take j).filter (fun (c : Chunk) => match c with | .w w => w != w!"a" && w != w!"an" | _ => true), np'.drop j)
      | none => ([], np')
    -- (a family of maps between two types of the article, `a family of maps from $X$ to $Y$`:
    -- a map of the indices into the maps, of which the words about families of maps are read)
    let typeNamed (nm : Codes) : Option Nat :=
      ((st0.envBinders ++ st0.fixed.map (·.2)).findSome? fun b =>
        match b.ty with | .kind n => if b.name == nm then some n else none | _ => none) <|>
      (st0.tyVars.zipIdx.filter fun e => e.1.1 == nm).getLast?.map (·.2)
    let mapFam : Option (Codes × Codes × Codes) := match Grammar.kw [w!"set", w!"of"] np' with
      | some [.w m, .m [.id f], .w fr, .m xs, .w to, .m ys] =>
        if (m == w!"maps" || m == w!"functions") && fr == w!"from" && to == w!"to" then
          (tyNameOf xs).bind fun x => (tyNameOf ys).map fun y => (f, x, y)
        else none
      | _ => none
    if let some (f, x, y) := mapFam then
      let some a := typeNamed x | fail E.finding (w!"the maps of a family are between types that the article binds: " ++ x)
      -- (into the real numbers, `a family of maps from $X$ to $\mathbb{R}$`: a family of real
      -- functions on the type, `Elab.ensureMapFamily`)
      let some b := (if y == w!"\\mathbb{R}" then some Ty.real else (typeNamed y).map Ty.tvar)
        | fail E.finding (w!"the maps of a family are between types that the article binds: " ++ y)
      let mty : Ty := .fn (.tvar a) b
      Elab.ensureMaps mty
      Elab.ensureMapFamily (.tvar n) (.tvar a) b
      return ⟨f, .fn (.tvar n) mty, none⟩
    -- (a family of sets of objects of a noun, `a family of sets of subsets of $X$`: where the
    -- phrase is not read as a family of objects of one noun, each member is a set of such
    -- objects, `a set of subsets of $X$`)
    let setsOf : Option (List Chunk) := (Grammar.kw [w!"set", w!"of", w!"sets", w!"of"] np').map fun rest =>
      [Chunk.w w!"set", Chunk.w w!"of"] ++ rest
    let stF ← get
    let b ← match setOfElems st0.vocab np', setsOf with
      | some np1, none => nounPhrase1 np1 outer
      | some np1, some np2 => tryCatch (nounPhrase1 np1 outer) fun _ => do
          set stF
          nounPhrase1 np2 outer
      | none, some np2 => nounPhrase1 np2 outer
      | none, none => fail E.finding w!"a family is of objects of a noun: Let $(A_i)_{i\\in I}$ be a family of subsets of $X$"
    let ity : Ty := .tvar n
    let fty : Ty := .fn ity b.ty
    -- (the entries of two types about a family of sets of subsets are read between the indices
    -- and the type of the elements)
    if setsOf.isSome then
      if let .fn (.fn (.tvar el) .prop) .prop := b.ty then Elab.ensureMaps (.fn ity (.tvar el))
    -- (the words of the vocabulary about maps are read of the family from here on: `the
    -- coproduct of the members of $X$`)
    Elab.ensureMaps fty
    let each : Tm := match b.pred with
      | some p => .all ity (Notation.headBeta 4 (.app (shift 2 0 p) (.app (.loc 1) (.loc 0))))
      | none => .tt
    let adj ← if pre.isEmpty then pure Tm.tt else do
      Elab.ensureMaps fty
      let V := (← get).vocab
      let some m := V.mods.find? (fun (m : Modifier) => m.ty == fty && m.prenominal &&
          match matchPhrase m.phrase pre with | some (none, []) => true | _ => false)
        | fail E.noun (((pre.filterMap fun (c : Chunk) => match c with | .w w => some w | _ => none).intersperse [32]).flatten ++ w!" family")
      pure (Notation.betaApply m.pred [.loc 0])
    let body := Tm.mkAnd each adj
    return ⟨b.name, fty, if body == .tt then none else some (.lam fty .tt body)⟩
  let st00 ← get
  let np := objNounWords st00.objNouns np
  -- `continuous $f$` (`Let $f,g$ be continuous.`): words before a letter, without a noun, are of
  -- a number (`every positive $x$`); where they do not fit a number, as `@some` below
  -- (`differentiable $f$ at $x_0$`, `continuous $f$ on $[a,b]$`: the words of a preposition after
  -- the letter, `Let $f,g$ be continuous on $[a,b]$.`)
  let mut np := np
  let ws := np.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
  if let .m v :: post := np.drop ws.length then
    let isVar := match v with | [.id _] | [.cmd _] => true | _ => Grammar.subName v
    -- (no word of a noun of the vocabulary among the words)
    let V := (← get).vocab
    let lastWords : List Codes := V.nouns.flatMap fun n =>
      (match n.sing.getLast? with | some (.w x) => [x] | _ => []) ++ (match n.plural.getLast? with | some (.w x) => [x] | _ => [])
    let noNoun (c : Chunk) : Bool := match c with
      | .w w => w != w!"@some" && w != w!"@the" && !lastWords.contains w
      | _ => true
    let postOk := match post with
      | [] => true
      | .w p :: _ => [w!"on", w!"at", w!"in", w!"over", w!"from", w!"to"].contains p
      | _ => false
    if isVar && !ws.isEmpty && postOk && ws.all noNoun && post.all noNoun then
      let r ← tryCatch (do discard <| nounPhrase0 np outer; pure none) (fun e => pure (some e))
      set st00
      if (r.map (·.code)) == some E.type then np := [.w w!"@some", .m v] ++ ws ++ post
  -- `@some $f$ continuous on $[a,b]$` (`Let $f$ be continuous on $[a,b]$.`, words without a
  -- noun): the one kind of object of the vocabulary that the words fit, with its noun (a number
  -- where they fit one)
  if let .w sm :: .m v :: post := np then
    if sm == w!"@some" then
      let V := (← get).vocab
      let bases : List (List Codes) := [[w!"real", w!"number"], [w!"function"], [w!"sequence"], [w!"set"],
        [w!"matrix"], [w!"vector"], [w!"graph"], [w!"permutation"], [w!"complex", w!"number"],
        [w!"random", w!"variable"], [w!"polynomial"]]
      -- (the fields of the words: `odd` of the field `numbers` is said of numbers, of
      -- `realfunctions` of functions; a noun of the core takes the words of every field)
      let firstWord : Option Codes := post.findSome? fun c => match c with | .w w => some w | _ => none
      let wordFields : List Codes := match firstWord with
        | some w =>
          ((V.adjectives.filter fun a => a.words.head? == some w).map (·.field)) ++
          ((V.mods.filter fun m => match m.phrase.head? with | some (.w x) => x == w | _ => false).map (·.field))
        | none => []
      let present := bases.filter fun b => V.nouns.any fun n => n.sing == b.map PItem.w && n.arg.isNone
      let ofWordField (b : List Codes) : Bool := V.nouns.any fun n => n.sing == b.map PItem.w && n.arg.isNone &&
        (wordFields.isEmpty || n.field.isEmpty || wordFields.contains n.field)
      let allWords := post.all fun c => match c with | .w _ | .p 45 => true | _ => false
      -- (the words before a preposition before the noun, the phrase of the preposition after
      -- it: `continuous function on $[a,b]$ $f$`)
      let pre := post.takeWhile fun c => match c with
        | .w w => ![w!"on", w!"at", w!"in", w!"over", w!"from", w!"to", w!"with", w!"of"].contains w
        | .p 45 => true
        | _ => false
      let rest := post.drop pre.length
      -- (the words are a noun of the vocabulary themselves, `Let $x$ be real with $x\le D$.`: that
      -- noun, `real $x$ with $x\le D$`, before the kinds of objects that its words would fit as an
      -- adjective, `real function`)
      let preWs := pre.filterMap fun c => match c with | .w w => some w | _ => none
      if !preWs.isEmpty && preWs.length == pre.length &&
          V.nouns.any (fun n => n.sing == preWs.map PItem.w && n.arg.isNone) then
        match ← tryCatch (some <$> nounPhrase0 (pre ++ [.m v] ++ rest) outer) (fun _ => pure none) with
        | some bi => return bi
        | none => set st00
      let cands : List (List Codes × List Chunk) := present.flatMap fun b =>
        let noun : List Chunk := b.map Chunk.w
        let vm : Chunk := .m v
        ([noun ++ [vm] ++ post] ++ (if allWords then [post ++ noun ++ [vm]] else []) ++
          (if !pre.isEmpty && !rest.isEmpty then [pre ++ noun ++ rest ++ [vm]] else []) ++
          -- (`twice differentiable function $f$ with …`: the variable before the condition)
          (if !pre.isEmpty && (match rest with | .w w :: _ => w == w!"with" | _ => false) then [pre ++ noun ++ [vm] ++ rest] else []) ++
          -- (`continuous function on $[a,b]$ $f$ with …`: after the phrase, before the condition)
          (match rest.findIdx? (fun c => match c with | .w w => w == w!"with" | _ => false) with
            | some k => if !pre.isEmpty && k > 0 then [pre ++ noun ++ rest.take k ++ [vm] ++ rest.drop k] else []
            | none => [])).map (b, ·)
      let mut fits : List (List Codes × List Chunk × BindInfo) := []
      -- (a letter that nothing defines, `on $[a,b]$`: for the caller to bind, then read again)
      let mut undef : Option Err := none
      for (b, c) in cands do
        match ← tryCatch (Sum.inl <$> nounPhrase0 c outer) (fun e => pure (Sum.inr e)) with
        | .inl bi => fits := fits ++ [(b, c, bi)]
        | .inr e => if (e.code == E.undefined || e.code == E.free) && undef.isNone then undef := some e
        set st00
      let kinds := fits.foldl (fun acc (b, c, bi) =>
        if acc.any (fun (_, _, b') => b'.ty == bi.ty && b'.pred == bi.pred) then acc else acc ++ [(b, c, bi)]) []
      -- (a number where the words fit one, as `every positive $x$`)
      let kinds := match kinds.find? (fun (b, _, _) => b == [w!"real", w!"number"]) with
        | some k => [k]
        | none => kinds
      -- (of one type, the general kind: a function, not a sequence or a polynomial, which are
      -- functions of their own kind)
      -- (the kinds of the field of the words, where it has any: `convergent` of the field `series`
      -- is said of sequences, not of the functions of `realfunctions`)
      let inField : List (List Codes × List Chunk × BindInfo) := kinds.filter fun (b, _, _) => ofWordField b
      let kinds : List (List Codes × List Chunk × BindInfo) :=
        if kinds.length < 2 || inField.isEmpty then kinds else inField
      -- (otherwise, of one type, the general kind: `twice differentiable` of the field `calculus`
      -- is said of functions, not of sequences or polynomials, functions of a kind of their own)
      let general (b : List Codes) : Bool := V.nouns.any fun n => n.sing == b.map PItem.w && n.arg.isNone &&
        (match n.pred with | .lam _ _ .tt => true | _ => false)
      let kinds : List (List Codes × List Chunk × BindInfo) := kinds.filter fun (b, _, bi) =>
        general b || !(kinds.any fun (b', _, bi') => bi'.ty == bi.ty && general b')
      match kinds with
      | [(_, c, _)] => return ← nounPhrase0 c outer
      | [] =>
        if let some e := undef then throw e
        fail E.finding (w!"say what kind of object " ++ (varName v |>.getD []) ++ w!" is, with a noun (Let $f$ be a continuous function on $[a,b]$.)")
      | _ =>
        -- (the kinds by their nouns, each once: `a real number or a function`)
        let names := (kinds.map fun (b, _, _) => w!" ".intercalate b).eraseDups
        let art (n : Codes) : Codes := (if [97, 101, 105, 111, 117].contains (n.headD 0) then w!"an " else w!"a ") ++ n
        let arts := names.map art
        let listed := match arts.reverse with
          | last :: more@(_ :: _) => w!", ".intercalate more.reverse ++ w!" or " ++ last
          | _ => w!", ".intercalate arts
        fail E.finding (w!"the words fit several kinds of objects (" ++ listed ++
          w!"): say what kind of object " ++ (varName v |>.getD []) ++ w!" is, with a noun (Let $f$ be a continuous function on $[a,b]$.)")
  -- `Let $f\in K[x]$ be a nonzero polynomial of degree $n$`: a polynomial over the ring of the
  -- coefficients of its domain (not over its domain), read first
  let polyOver : Option (List Chunk) := do
    let k ← np.findSome? fun c => match c with
      | .m [.id _, .cmd i, .id r, .sym 91, .id _, .sym 93] => if i == w!"in" then some r else none
      | _ => none
    let j ← np.findIdx? fun c => match c with | .w w => w == w!"polynomial" || w == w!"polynomials" | _ => false
    if (match np[j + 1]? with | some (.w o) => o == w!"over" | _ => false) then none
    let at_ := if (match np[j + 1]? with | some (.m _) => true | _ => false) then j + 2 else j + 1
    some (np.take at_ ++ [.w w!"over", .m [.id k]] ++ np.drop at_)
  if let some np' := polyOver then
    if let some b ← tryCatch (some <$> nounPhrase0 np' outer) (fun _ => pure none) then return b
    set st00
  -- (`increasing sequence that is bounded above`: the words after `that is` follow the noun,
  -- `increasing sequence bounded above`)
  let relFree : Option (List Chunk) := do
    let i ← (List.range np.length).find? fun i => match (np[i]? : Option Chunk), (np[i + 1]? : Option Chunk), (np[i + 2]? : Option Chunk) with
      | some (.w t), some (.w b), some (.w _) => (t == w!"that" || t == w!"which") && (b == w!"is" || b == w!"are") && i > 0
      | _, _, _ => false
    some (np.take i ++ np.drop (i + 2))
  if let some np' := relFree then
    if let some b ← tryCatch (some <$> nounPhrase0 np' outer) (fun _ => pure none) then return b
    set st00
  -- (`divisor of $n$ $d$ with $d>1$`: the variable after the noun's complement, before more
  -- words, as `divisor $d$ of $n$ with $d>1$`)
  let varAfterComp : Option (List Chunk) := do
    let k ← np.findIdx? fun c => match c with | .w w => w == w!"of" | _ => false
    if k == 0 || !((np.take k).all fun c => match c with | .w _ | .p 45 => true | _ => false) then none
    match np.drop k with
    | .w _ :: .m x :: .m v :: rest@(_ :: _) =>
      let _ ← varName v
      some (np.take k ++ [.m v, .w w!"of", .m x] ++ rest)
    | _ => none
  if let some np' := varAfterComp then
    if let some b ← tryCatch (some <$> nounPhrase0 np' outer) (fun _ => pure none) then return b
    set st00
  -- (`convergent sequence $(a_n)$ of real numbers with …`: a sequence's variable before the
  -- words of its terms, as `convergent sequence of real numbers $(a_n)$ with …`)
  let seqBeforeOf : Option (List Chunk) := do
    let k ← np.findIdx? fun c => match c with | .m _ => true | _ => false
    let .m v :: .w o :: post := np.drop k | none
    if o != w!"of" || !Grammar.seqParenName v then none
    let words := post.takeWhile fun c => match c with
      | .w w => w != w!"with" && w != w!"such" && w != w!"that" && w != w!"which" | .p 45 => true | _ => false
    if words.isEmpty then none
    some (np.take k ++ [.w o] ++ words ++ [.m v] ++ post.drop words.length)
  if let some np' := seqBeforeOf then
    if let some b ← tryCatch (some <$> nounPhrase0 np' outer) (fun _ => pure none) then return b
    set st00
  -- (`with more than $n-1$ edges`: `with at least $\lfloor n-1\rfloor+1$ edges`; `fewer than`,
  -- `less than`: `at most $\lceil k\rceil-1$`, after `with` or `and`; `exactly $k$`: `$k$`)
  let rec counted : Nat → List Chunk → List Chunk
    | 0, cs => cs
    | f + 1, .w a :: .w m :: .w t :: .m k :: rest =>
      if (a == w!"with" || a == w!"and") && t == w!"than" && (m == w!"more" || m == w!"fewer" || m == w!"less") then
        -- (of a number of objects: more than `k` is at least `⌊k⌋+1`, fewer than `k` at most `⌈k⌉-1`)
        if m == w!"more" then .w a :: .w w!"at" :: .w w!"least" :: .m ([.cmd w!"lfloor"] ++ k ++ [.cmd w!"rfloor", .sym 43, .digit 1]) :: counted f rest
        else .w a :: .w w!"at" :: .w w!"most" :: .m ([.cmd w!"lceil"] ++ k ++ [.cmd w!"rceil", .sym 45, .digit 1]) :: counted f rest
      else .w a :: counted f (.w m :: .w t :: .m k :: rest)
    | f + 1, .w a :: .w e :: .m k :: rest =>
      if (a == w!"with" || a == w!"and") && e == w!"exactly" then .w a :: .m k :: counted f rest
      else .w a :: counted f (.w e :: .m k :: rest)
    | f + 1, c :: rest => c :: counted f rest
    | _, [] => []
  let npc := counted (np.length + 1) np
  if np.any (fun c => match c with | .w w => w == w!"than" || w == w!"exactly" | _ => false) then
    if let some b ← tryCatch (some <$> nounPhrase0 npc outer) (fun _ => pure none) then return b
    set st00
  tryCatch (nounPhrase0 np outer) fun e00 => do
  set st00
  -- (`function differentiable on $(a,b)$`: as `differentiable function on $(a,b)$`)
  -- (a letter that nothing defines, `on $(a,b)$`: for the caller to bind, then read again)
  for np' in ([some np, relFree].filterMap id).filterMap (postAdjForm (← get).vocab) do
    match ← tryCatch (Sum.inl <$> nounPhrase0 np' outer) (fun e => pure (Sum.inr e)) with
    | .inl b => return b
    | .inr e => if e.code == E.undefined || e.code == E.free then throw e
    set st00
  -- (a sequence of maps between two types of the article, or of real functions on one, `Let
  -- $(f_n)_{n\ge0}$ be a sequence of maps from $X$ to $\mathbb{R}$.`: a map of the numbers into
  -- the maps, meant at the natural numbers, as a sequence of subsets is)
  let seqMaps : Option (List MTok × Codes × Codes) :=
    let cs := np.filter (fun (c : Chunk) => match c with | .w w => w != w!"a" && w != w!"an" | _ => true)
    let ws := cs.filterMap fun (c : Chunk) => match c with | .w w => some w | _ => none
    let ms := cs.filterMap fun (c : Chunk) => match c with | .m t => some t | _ => none
    if cs.length != ws.length + ms.length || ms.length != 3 then none else
    if !(ws == [w!"sequence", w!"of", w!"maps", w!"from", w!"to"] ||
        ws == [w!"sequence", w!"of", w!"functions", w!"from", w!"to"]) then none else
    let after (p : Codes) : Option (List MTok) := (List.range cs.length).findSome? fun i =>
      match (cs[i]? : Option Chunk), (cs[i + 1]? : Option Chunk) with
      | some (.w w), some (.m t) => if w == p then some t else none
      | _, _ => none
    -- (the variable: the formula that is not after `from` or `to`)
    let var : Option (List MTok) := (List.range cs.length).findSome? fun i =>
      match (cs[i]? : Option Chunk) with
      | some (.m t) => (match (if i == 0 then none else cs[i - 1]? : Option Chunk) with
        | some (.w w) => if w == w!"from" || w == w!"to" then none else some t
        | _ => some t)
      | _ => none
    match after w!"from", after w!"to", var with
    | some [.id x], some [.id y], some vts => some (vts, x, y)
    | _, _, _ => none
  if let some (vts, x, y) := seqMaps then
    if let some v := varName vts then
      let stS ← get
      let typeNamed (nm : Codes) : Option Nat :=
        ((stS.envBinders ++ stS.fixed.map (·.2)).findSome? fun b =>
          match b.ty with | .kind n => if b.name == nm then some n else none | _ => none) <|>
        (stS.tyVars.zipIdx.filter fun e => e.1.1 == nm).getLast?.map (·.2)
      if let (some a, some b) := (typeNamed x, (if y == w!"\\mathbb{R}" then some Ty.real else (typeNamed y).map Ty.tvar)) then
        let mty : Ty := .fn (.tvar a) b
        Elab.ensureMaps mty
        modify fun st => { st with infSeqs := (st.curEnv, v) :: st.infSeqs.filter (·.2 != v), pendingSeq := false }
        let sty : Ty := .fn .real mty
        return ⟨v, sty, some (.lam sty .tt (Elab.conjAll []))⟩
  -- (a function of the maps between two types, `Let $G$ be a functional of maps from $X$ to
  -- $\mathbb{R}$ with values in $\mathbb{R}$.`: a map of the type of the maps from a type of the
  -- article, into the numbers, a type of the vocabulary with a name of its own or a type of the
  -- article, to the numbers or to a type of the article: `(X → ℝ) → ℝ`, `(I → ℂ) → E`. The
  -- entries about such a map are entries of the one type, or of the two where the values are
  -- in a type of the article. Read only here, where the words were no noun phrase before.)
  let funcMaps : Option (List MTok × Codes × Codes × Codes) :=
    let cs := np.filter (fun (c : Chunk) => match c with | .w w => w != w!"a" && w != w!"an" | _ => true)
    let ws := cs.filterMap fun (c : Chunk) => match c with | .w w => some w | _ => none
    let ms := cs.filterMap fun (c : Chunk) => match c with | .m t => some t | _ => none
    if cs.length != ws.length + ms.length || ms.length != 4 then none else
    if !(ws == [w!"functional", w!"of", w!"maps", w!"from", w!"to", w!"with", w!"values", w!"in"]) then none else
    let after (p : Codes) : Option (List MTok) := (List.range cs.length).findSome? fun i =>
      match (cs[i]? : Option Chunk), (cs[i + 1]? : Option Chunk) with
      | some (.w w), some (.m t) => if w == p then some t else none
      | _, _ => none
    -- (the variable: the formula that is not after `from`, `to` or `in`)
    let var : Option (List MTok) := (List.range cs.length).findSome? fun i =>
      match (cs[i]? : Option Chunk) with
      | some (.m t) => (match (if i == 0 then none else cs[i - 1]? : Option Chunk) with
        | some (.w w) => if w == w!"from" || w == w!"to" || w == w!"in" then none else some t
        | _ => some t)
      | _ => none
    match after w!"from", after w!"to", after w!"in", var with
    | some [.id x], some [.id y], some [.id z], some vts => some (vts, x, y, z)
    | _, _, _, _ => none
  if let some (vts, x, y, z) := funcMaps then
    if let some v := varName vts then
      let stS ← get
      let typeNamed (nm : Codes) : Option Nat :=
        ((stS.envBinders ++ stS.fixed.map (·.2)).findSome? fun b =>
          match b.ty with | .kind n => if b.name == nm then some n else none | _ => none) <|>
        (stS.tyVars.zipIdx.filter fun e => e.1.1 == nm).getLast?.map (·.2)
      -- (a type of the vocabulary with a name of its own, `\mathbb{C}`)
      let ownNamed (nm : Codes) : Option Ty :=
        (stS.vocab.symbols.find? fun sy => sy.sym == nm && sy.const.isNone && Elab.isBase sy.ty).map (·.ty)
      let target (nm : Codes) : Option Ty :=
        if nm == w!"\\mathbb{R}" then some Ty.real else (typeNamed nm).map Ty.tvar
      if let (some a, some b, some c) := (typeNamed x, (target y <|> ownNamed y), target z) then
        let mty : Ty := .fn (.tvar a) b
        Elab.ensureMaps mty
        -- (the entries of two types about such a map into a type of the article are read at
        -- the type of the indices and that type)
        if c != .real then Elab.ensureMaps (.fn (.tvar a) c)
        return ⟨v, .fn mty c, none⟩
  if let some (np', vts, condCs) := seqOfElems (← get).vocab np then
    if let some v := varName vts then
      if let some b ← tryCatch (some <$> nounPhrase0 np' outer) (fun _ => pure none) then
        if b.name.isEmpty then
          let each : Tm := match b.pred with
            | some p => .app (shift 2 0 p) (.app (.loc 1) (.loc 0))
            | none => .tt
          modify fun st => { st with infSeqs := (st.curEnv, v) :: st.infSeqs.filter (·.2 != v), pendingSeq := false }
          let sty : Ty := .fn .real b.ty
          -- (`with $A_{n+1}\subseteq A_n$ for all $n$`: conditions on the terms, stated where
          -- the sequence is bound)
          let (ms, left) := condsOf (fun _ => false) 4 condCs []
          if !left.isEmpty then throw e00
          let cs ← ms.mapM fun m => do
            let (p, pty) ← Elab.term 100000 ((v, sty) :: outer) none m
            if pty != .prop then fail E.type
            pure p
          let terms : List Tm := if each == .tt then [] else [Tm.all .real (.imp (.app (.prim .isNat) (.loc 0)) each)]
          return ⟨v, sty, some (.lam sty .tt (Elab.conjAll (terms ++ cs)))⟩
    set st00
  -- (`subgroup of index $2$ in $G$`: the object after `in` as the noun's complement)
  if !(e00.code == E.undefined || e00.code == E.free) then
    for np' in compInForms np do
      if let some b ← tryCatch (some <$> nounPhrase0 np' outer) (fun _ => pure none) then return b
      set st00
  throw e00

/-- `nounPhraseWith`; and `a morphism $f$ from $X$ to $Y$ in $C$`: a morphism from `X` to `Y`, whose
category is the one that the words name. -/
def nounPhrase (np : List Chunk) (outer : Scope := []) : M BindInfo := do
  let some (np', c) := morphismIn? np | nounPhraseWith np outer
  let st0 ← get
  let some ty ← tryCatch (some <$> categoryOf c outer) (fun _ => pure none) | do set st0; nounPhraseWith np outer
  set st0
  let b ← nounPhraseWith np' outer
  match b.ty with
  | .tapp (.tcon _) t =>
    if t == ty then pure b else
      fail E.finding w!"the ends of the morphism are not objects of the category that the sentence names after `in`"
  | _ => do set st0; nounPhraseWith np outer

/-- The subformulas of a formula. -/
def mtChildren : MT → List MT
  | .sub b i | .sup b i => [b, i]
  | .hat x | .neg x | .abs x | .lnot x => [x]
  | .app f as => f :: as
  | .add x y | .minus x y | .mul x y | .div x y | .frac x y | .equiv x y
  | .land x y | .lor x y | .limp x y | .liff x y => [x, y]
  | .minm xs | .maxm xs | .tuple xs | .conj xs | .finset xs => xs
  | .int lo hi b _ => [lo, hi, b]
  | .interval a b | .ival a b _ _ => [a, b]
  | .setOf p d cs => p :: d :: cs
  | .setCond p cs => p :: cs
  | .image e _ d => [e, d]
  | .mapsto p b => [p, b]
  | .chain x rs => x :: rs.map (·.2)
  | .cases rows => rows.flatMap fun (a, b) => [a, b]
  | .sig n d c => [n, d, c]
  | .extr _ s | .bound _ s => [s]
  | .bigop _ _ lo hi b => [lo, hi, b]
  | .quant _ _ d b => [d, b]
  | .limit _ t b => [t, b]
  | _ => []

/-- The bases of the subscripted symbols of a formula (`x` of `x_i`). -/
def subBases : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m =>
    (match m with | .sub (.id k) _ => [k] | _ => []) ++ (mtChildren m).flatMap (subBases f)

/-- The names with a letter as subscript in a formula (`x_k`, as one name). -/
def subKeys : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m =>
    (match m with | .sub (.id k) (.id i) => [k ++ [95] ++ i] | _ => []) ++ (mtChildren m).flatMap (subKeys f)

/-- The variables of the result or the proof that a formula uses under a name with a
letter as subscript: after `Let $x_k>0$.`, a later `$x_k$` is that variable (a name with
a number as subscript, `x_1`, is among the free identifiers already). Only a name that
is bound is found: `S_s` of a family `S` stays the family at `s`. -/
def envSubKeys (st : St) (bound : List Codes) (m : MT) : List Codes :=
  (subKeys 64 m).eraseDups.filter fun n =>
    !bound.contains n && (st.envBinders.any (·.name == n) || st.fixed.any (·.2.name == n))

/-- The variables of the result or the proof that a formula uses as the base of a subscript,
when no family of the article has that name: a kernel `F` in its component `F_S`; a natural
transformation `\alpha` in its component `\alpha_X`, a functor `F` in `F_X` (an object of a sort
of categories, one whose constructor has a composition, `Elab.builtCompositionOf`). -/
def subBaseVars (st : St) (bound : List Codes) (m : MT) : List Codes :=
  (subBases 64 m).eraseDups.filter fun k =>
    !bound.contains k && st.envBinders.any (fun b => b.name == k && match b.ty with
      | .fn _ _ => true
      | .tapp _ _ => (Elab.twoArgCons b.ty).any fun c => (Elab.builtCompositionOf st.vocab c).isSome
      | _ => false) &&
      !(st.globs.any fun g => g.key == k && g.family)

/-- The superscripts `c` of the sets `A` in a formula (`A^c`, with `isSet` on the names), with
repetitions. -/
def complSups (isSet : Codes → Bool) : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m =>
    (match m with | .sup (.id k) (.id [99]) => if isSet k then [[99]] else [] | _ => []) ++
      (mtChildren m).flatMap (complSups isSet f)

/-- The free identifiers `free` of a condition `m` (with repetitions) without the letters
that occur in it only as the subscript of a name that the scope binds (`k` in `x_k`,
after `Let $x_k>0$.`): such a letter is part of the name, not a variable. -/
def dropBoundIndices (st : St) (m : MT) (free : List Codes) : List Codes :=
  let keys := (subKeys 64 m).filter fun n =>
    st.envBinders.any (·.name == n) || st.fixed.any (·.2.name == n)
  -- (the letter of a symbol with a numeral as superscript, `\Phi` of `\Phi^2`, is no variable)
  let free := free.filter fun i => !(st.globs.any fun g => Elab.powerName g.key == some i)
  -- (`A^c` of a set `A` that the scope binds is its complement, which `Elab.term` reads before
  -- a power: the letter `c` is no variable where each of its uses is such a superscript; nor
  -- is `\complement` of `A^{\complement}`)
  let isSet (k : Codes) : Bool := (st.envBinders ++ st.fixed.map (·.2)).any fun b =>
    b.name == k && (match b.ty with | .fn _ .prop => true | _ => false)
  let compl := complSups isSet 64 m
  let free := free.filter fun i =>
    i != w!"\\complement" && !(i == [99] && (free.filter (· == i)).length ≤ compl.length)
  -- (a family at a numeral, `Q_1` of the family `Q_t`, is no variable)
  let famAt (i : Codes) : Bool :=
    let ds := i.reverse.takeWhile fun c => 48 ≤ c && c ≤ 57
    let rest := i.reverse.drop ds.length
    match rest with
    | 95 :: k => !ds.isEmpty && st.globs.any fun g => g.family && g.key == k.reverse
    | _ => false
  let free := free.filter fun i => !famAt i
  free.filter fun i =>
    let asIndex := (keys.filter fun n =>
      i.length < n.length && n.drop (n.length - i.length - 1) == [95] ++ i).length
    asIndex == 0 || asIndex < (free.filter (· == i)).length

/-- `x_3` as the term of a sequence `x` among the binders `bs` (a variable whose values are
functions of a real number into a type of the vocabulary): the name `x`. Also `p_1` of an
element `p` of a type that the article binds, which has no subscripts but its components
(of a pair), where no binder has the name `p_1` itself. -/
def termOfSeq (bs : List BindInfo) (n : Codes) : Option Codes :=
  if bs.any (·.name == n) then none else
  (bs.find? fun b =>
    (match b.ty with | .fn .real (.base _) | .tvar _ => true | _ => false) &&
    n.length > b.name.length + 1 && n.take (b.name.length + 1) == b.name ++ [95] &&
    (n.drop (b.name.length + 1)).all fun c => 48 ≤ c && c ≤ 57).map (·.name)

/-- The operation and relation symbols of a formula that are names (`Math.opSyms`,
`Math.relSyms`, `\sim`): of `$x\star y$` and of `$x\preceq y$`. -/
def symsOf : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m => (mtChildren m).flatMap (symsOf f) ++ (match m with
    | .chain _ rs => rs.filterMap fun (r, _) => match r with
      | .named n => some n
      | .sim => some w!"\\sim"
      | _ => none
    | .app (.id h) [_, _] => if h.head? == some 92 && Math.opSyms.contains (h.drop 1) then [h] else []
    | _ => [])

/-- The names in a formula. -/
def namesIn : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m => match m with
    | .id n => [n]
    | m => (mtChildren m).flatMap (namesIn f)

/-- The variables that the symbols of a formula use: a symbol that the result or the text
has bound is that variable, and one with a notation of the article (`We write $x\preceq y$
if $f(x)=f(y)$.`) uses the variables that the notation's right side names. -/
def symUses (st : St) (m : MT) : List Codes :=
  let known (v : Codes) : Bool := st.envBinders.any (·.name == v) || st.fixed.any (·.2.name == v)
  (symsOf 64 m).eraseDups.flatMap fun n =>
    if known n then [n] else
    let defined := st.globs.zipIdx.any fun (g, i) => g.key == n && Elab.visibleIn st i
    match st.symMacroFor n with
    | some c => if c.env.isSome || !defined then (namesIn 64 c.body).eraseDups.filter known else []
    | none => []

/-- The sequences of the scope among the free identifiers `ids` of a formula `m`: the
term `x_1` of a sequence `x` is `x`; and the variables of the scope whose name has a
letter as subscript. -/
def seqFree (st : St) (bound : List Codes) (m : MT) (ids : List Codes) : List Codes :=
  -- (`x_1` of a variable `x` of the scope that is a sequence of points of a vocabulary's
  -- type, `Let $x$ be a sequence in $[0,1]$`, is its term: the variable is `x`)
  let ids := ids.map fun n => (termOfSeq (st.envBinders ++ st.fixed.map (·.2)) n).getD n
  let seqs := (subBases 64 m).filter fun k => st.seqs.any (·.1 == k) && !bound.contains k
  ids.filter (fun n => !seqs.any fun k => k ++ [95] == n.take (k.length + 1)) ++ seqs ++
    envSubKeys st bound m ++ symUses st m

/-- A standard constant is not a variable of a condition (`If $x=\frac{\pi}{2}$`, `for
every $x\in\mathbb{R}$`). -/
def constName (n : Codes) : Bool := (Elab.builtinConst n).isSome || n == w!"\\infty"

/-- Free identifiers of a formula (for `On I,`). -/
def freeIds : Nat → List Codes → MT → List Codes
  | 0, _, _ => []
  | f + 1, bound, m =>
    match m with
    -- (`@the`, `@norm`: markers of the parser, no variables)
    -- (a category of the vocabulary has the type of its complement, `Elab.categoryName`)
    | .id n => if bound.contains n || n == [42] || n == [39] || n.head? == some 64 then [] else
      match Elab.categoryOfName n with
      | some (_, x?) => x?.toList.filter (!bound.contains ·)
      | none => [n]
    | .num _ => []
    -- the base of `e_b` is a symbol, not a variable; `a_0` may be a variable
    | .sub (.id k) i =>
      -- (`x_1` of a bound sequence `x` is its term)
      let key : List Codes := match i with
        | .num n => if bound.contains k then [] else [k ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat]
        | _ => []
      key.filter (!bound.contains ·) ++ freeIds f bound i
    | .sub b i => freeIds f bound b ++ freeIds f bound i
    -- a starred name is a symbol of its own (`\tau^*`)
    | .sup (.id k) (.id [42]) => if bound.contains (k ++ [94, 42]) then [] else [k ++ [94, 42]]
    | .sup b e => freeIds f bound b ++ freeIds f bound e
    -- `\hat x` is the name `\hat{x}`, or `\widehat` applied to `x`
    | .hat (.id k) =>
      let v := [92] ++ w!"hat{" ++ k ++ [125]
      (if bound.contains v then [] else [v]) ++ (if bound.contains k then [] else [k])
    | .hat x | .neg x | .abs x => freeIds f bound x
    -- (the operations on sets are no identifiers: `A\cup(N\times[0,1])`)
    -- (a display with a bound after it, `φ,\qquad x>0`: where the letter of the bound is not
    -- bound, the bound binds it; its free letters are those of that reading)
    | .app (.id [64, 101, 105, 116, 104, 101, 114]) [_, side] => freeIds f bound side
    | .app (.id op) [x, y] =>
      -- (`K[x]`: the letter of the polynomials is no variable)
      if op == w!"@polyring" then freeIds f bound x else
      (if op == w!"\\cup" || op == w!"\\cap" || op == w!"\\times" || op == w!"\\setminus" then []
        else freeIds f bound (.id op)) ++ freeIds f bound x ++ freeIds f bound y
    -- (`\bigcap_n U_n`: the index is bound)
    | .app (.id op) [.id v, lo, hi, b] =>
      if op == w!"@bigcap" || op == w!"@bigcup" then freeIds f bound lo ++ freeIds f bound hi ++ freeIds f (v :: bound) b
      else freeIds f bound (.id op) ++ ([MT.id v, lo, hi, b].flatMap (freeIds f bound))
    | .app h as => freeIds f bound h ++ (as.flatMap (freeIds f bound))
    | .add x y | .minus x y | .mul x y | .div x y | .frac x y => freeIds f bound x ++ freeIds f bound y
    | .minm xs | .maxm xs | .tuple xs | .conj xs => xs.flatMap (freeIds f bound)
    | .int lo hi b v => freeIds f bound lo ++ freeIds f bound hi ++ freeIds f (v :: bound) b
    | .interval a b => freeIds f bound a ++ freeIds f bound b
    -- (`X\sim\mathrm{Bin}(n,p)`: the name of the distribution is no variable)
    | .chain x rs => freeIds f bound x ++ rs.flatMap (fun r =>
        if r.1 == .sim then (match r.2 with
          | .app _ args => args.flatMap (freeIds f bound)
          | .mul _ y => freeIds f bound y
          -- (a letter is a variable, `$x\sim y$` for a relation that the article binds)
          | .id v => if v.length == 1 then freeIds f bound (.id v) else []
          | d => freeIds f bound d)
        else freeIds f bound r.2)
    | .mapsto p b => freeIds f (freeIds f [] p ++ bound) b
    | .ival a b _ _ => freeIds f bound a ++ freeIds f bound b
    | .setOf p d cs => freeIds f bound d ++ cs.flatMap (freeIds f (freeIds f [] p ++ bound))
    | .setCond p cs => cs.flatMap (freeIds f (freeIds f [] p ++ bound))
    | .image e v d => freeIds f bound d ++ freeIds f (v :: bound) e
    | .cases rows => rows.flatMap fun (a, b) => freeIds f bound a ++ freeIds f bound b
    | .equiv x y | .land x y | .lor x y | .limp x y | .liff x y =>
      freeIds f bound x ++ freeIds f bound y
    | .lnot x | .extr _ x | .bound _ x => freeIds f bound x
    | .finset xs => xs.flatMap (freeIds f bound)
    | .bigop _ v lo hi b => freeIds f bound lo ++ freeIds f bound hi ++ freeIds f (v :: bound) b
    -- (the domain may be a condition on the variables, `\varepsilon>0`)
    | .quant _ vs d b => freeIds f (vs ++ bound) d ++ freeIds f (vs ++ bound) b
    | .limit v t b => freeIds f bound t ++ freeIds f (v :: bound) b
    -- (the sets of a signature, `f\colon A\to B`)
    | .sig _ d c => freeIds f bound d ++ freeIds f bound c
    | .text _ => []

/-- The variables that a formula binds: of its sets, integrals, sums, limits, maps and
quantifiers. -/
def boundIds : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m =>
    let all (xs : List MT) := xs.flatMap (boundIds f)
    match m with
    | .id _ | .num _ | .sig .. | .text _ => []
    | .sub x y | .sup x y | .add x y | .minus x y | .mul x y | .div x y | .frac x y
    | .interval x y | .ival x y _ _ | .equiv x y | .land x y | .lor x y | .limp x y | .liff x y => all [x, y]
    | .hat x | .neg x | .abs x | .lnot x | .extr _ x | .bound _ x => boundIds f x
    | .app (.id op) [.id v, lo, hi, b] =>
      (if op == w!"@bigcap" || op == w!"@bigcup" then [v] else []) ++ all [lo, hi, b]
    | .app h as => all (h :: as)
    | .minm xs | .maxm xs | .tuple xs | .conj xs | .finset xs => all xs
    | .int lo hi b v => v :: all [lo, hi, b]
    | .chain x rs => all (x :: rs.map (·.2))
    | .mapsto p b => freeIds 64 [] p ++ boundIds f b
    | .setOf p d cs => freeIds 64 [] p ++ all (d :: cs)
    | .setCond p cs => freeIds 64 [] p ++ all cs
    | .image e v d => v :: all [e, d]
    | .cases rows => rows.flatMap fun (a, b) => all [a, b]
    | .bigop _ v lo hi b => v :: all [lo, hi, b]
    | .quant _ vs d b => vs ++ all [d, b]
    | .limit v t b => v :: all [t, b]

/-- A domain of multi-indices `\mathbb{N}_0^n` (`n ≥ 2`): the domain of the components and
`n`. -/
def multiIndex (d : MT) : Option (MT × Nat) :=
  match d with
  | .sup base (.num n) =>
    let nat := match base with
      | .id b => b == w!"\\mathbb{N}" || b == w!"\\mathbb{N}_0"
      | .sub (.id b) (.num 0) => b == w!"\\mathbb{N}"
      | _ => false
    if nat && 2 ≤ n && n ≤ 8 then some (base, n) else none
  -- `\mathbb{N}_0^n`, with both scripts on `\mathbb{N}`
  | .sub (.id b) (.sup (.num 0) (.num n)) =>
    if b == w!"\\mathbb{N}" && 2 ≤ n && n ≤ 8 then some (.sub (.id b) (.num 0), n) else none
  | _ => none

/-- A letter the article declares to be an integer (`Throughout, $p$ denotes an
integer.`) is one wherever it is bound: the condition joins its domain. -/
def declaredInts (bs : List BindInfo) : M (List BindInfo) := do
  let st ← get
  let isInt : Tm := .app (.prim .isInt) (.loc 0)
  pure (bs.map fun b =>
    if b.ty != .real || !st.letters.contains b.name then b else
    match b.pred with
    | none => { b with pred := some (.lam .real .tt isInt) }
    -- (already joined, when the binder was read by a binder that calls this one)
    | some (.lam _ _ (.and (.app (.prim .isInt) (.loc 0)) _)) => b
    | some q => { b with pred := some (.lam .real .tt (.and isInt (.app (shift 1 0 q) (.loc 0)))) })

/-- The condition that the variable `v` lies in the domain `d` of a binder, as a formula:
an interval by its bounds (`$b\ge0$` is the binder of `b` over `[0,\infty)`, and the
condition `b\ge0`), another domain by membership. -/
def condOfDomain (v : Codes) (d : MT) : MT :=
  let isInf (m : MT) : Bool := match m with | .id n => n == w!"\\infty" | _ => false
  match d with
  | .ival lo hi lopen hopen =>
    let lower : Option (Rel × MT) := match lo with
      | .neg m => if isInf m then none else some (if lopen then .gt else .ge, lo)
      | _ => some (if lopen then .gt else .ge, lo)
    let upper : Option (Rel × MT) := if isInf hi then none else some (if hopen then .lt else .le, hi)
    match lower, upper with
    | some (r, a), some (r', b) => .conj [.chain (.id v) [(r, a)], .chain (.id v) [(r', b)]]
    | some l, none => .chain (.id v) [l]
    | none, some u => .chain (.id v) [u]
    | none, none => .chain (.id v) [(.mem, d)]
  | _ => .chain (.id v) [(.mem, d)]

/-- The conjuncts of a condition (`with $a\ge0$ and $b\ge0$`), each read on its own. -/
def conjunctsOf : Nat → MT → List MT
  | 0, m => [m]
  | f + 1, .conj ms => ms.flatMap (conjunctsOf f)
  | _, m => [m]

/-- A condition on variables bound before it in the same binder (`with $a\ge0$`): it joins
the domain of the last of them that it mentions (the last variable, if it mentions none of
them), not simply the last one: in `Let $a$, $b$ and $c$ be real numbers with $a\ge0$`, the
condition on `a` must not ride on `c`, which the claim may leave unused. `φ` is read in the
scope of `before` and of the variables of `out` up to that one. -/
def attachOne (before out : List BindInfo) (φ : MT) : M (List BindInfo) := do
  if out.isEmpty then fail E.unsupported
  let mentioned := freeIds 64 [] φ
  let j := ((out.zipIdx.filter fun (b, _) => mentioned.contains b.name).map (·.2)).getLast?.getD (out.length - 1)
  let some last := out[j]? | fail E.unsupported
  let sc : Scope := ((before ++ out.take (j + 1)).map fun b => (b.name, b.ty)).reverse
  let (p, pty) ← Elab.term 100000 sc none φ
  if pty != .prop then fail E.type
  let pred := match last.pred with
    | some q => Tm.lam last.ty .tt (.and (.app (shift 1 0 q) (.loc 0)) (shift 1 0 p))
    | none => Tm.lam last.ty .tt (shift 1 0 p)
  pure (out.take j ++ [{ last with pred := some pred }] ++ out.drop (j + 1))

/-- `attachOne` for each conjunct (`with $a\ge0$ and $b\ge0$`: each condition on its own
variable, so that a claim that uses `a` alone keeps `a ≥ 0`). -/
def attachCond (before out : List BindInfo) (φ : MT) : M (List BindInfo) := do
  let mut o := out
  for m in conjunctsOf 8 φ do o ← attachOne before o m
  pure o

/-- `a vector space $V$ over a field $K$`: a complement that introduces its own object (a
preposition, `a` or `an`, words and a variable). The noun phrase of that object, and the
phrase with the variable in place of it. -/
def splitNested (np : List Chunk) : Option (List Chunk × List Chunk) := do
  let preps : List Codes := [w!"of", w!"over", w!"in", w!"on"]
  let i ← (List.range np.length).find? fun i => match (np[i]? : Option Chunk), (np[i + 1]? : Option Chunk) with
    | some (Chunk.w p), some (Chunk.w a) => preps.contains p && (a == w!"a" || a == w!"an")
    | _, _ => false
  let rest := np.drop (i + 2)
  let ws := rest.takeWhile fun (c : Chunk) => match c with | .w _ | .p 45 => true | _ => false
  if ws.isEmpty then none
  let some (Chunk.m ts) := (rest[ws.length]? : Option Chunk) | none
  let _ ← Math.parseFormula ts >>= fun m => match m with | .id _ => some () | _ => none
  -- (the variable at the end, with none before: the object's own, which a `Let` puts
  -- there, `Let $H$ be a subgroup of a cyclic group` as `subgroup of a cyclic group $H$`;
  -- the complement's object has no letter)
  let isMath (c : Chunk) : Bool := match c with | .m _ => true | _ => false
  if (rest.drop (ws.length + 1)).isEmpty && !(np.take i).any isMath then none
  some (ws ++ [.m ts], np.take (i + 1) ++ [.m ts] ++ rest.drop (ws.length + 1))

/-- `the set of all $x\in A$ such that $φ$` (`with`, `satisfying`; `… for all $y\in B$`,
`… for some $y\in B$` after the formula): the set of the elements of `A` that are so, as
`\{x\in A:φ\}` is. `none`: the noun phrase is not of this form. -/
def setOfSuch (np : List Chunk) (outer : Scope) : M (Option BindInfo) := do
  let .w t :: rest := np | return none
  if t != w!"@the" then return none
  let some (.m vts) := rest.getLast? | return none
  let some name := varName vts | return none
  let some r := Grammar.kw [w!"set", w!"of"] rest.dropLast <|> Grammar.kw [w!"class", w!"of"] rest.dropLast | return none
  let r := (Grammar.kw [w!"all"] r).getD r
  let .m ts :: r1 := r | return none
  let some ([v], d) := Grammar.binderMath ts | return none
  let some r2 := Grammar.kw [w!"such", w!"that"] r1 <|> Grammar.kw [w!"with"] r1 <|> Grammar.kw [w!"satisfying"] r1
    | return none
  let some (m, r3) := Grammar.formula r2 | return none
  -- (the quantifier after the formula)
  let some m := (match r3 with
    | [] => some m
    | _ => do
      let (isAll, r4) ← (Grammar.kw [w!"for", w!"all"] r3 <|> Grammar.kw [w!"for", w!"every"] r3 <|>
          Grammar.kw [w!"for", w!"each"] r3).map (true, ·) <|> (Grammar.kw [w!"for", w!"some"] r3).map (false, ·)
      let [.m qs] := r4 | none
      let (ws, e) ← Grammar.binderMath qs
      some (MT.quant isAll ws e m) : Option MT) | return none
  if (Elab.lookupLocal outer v).isSome then fail E.shadow v
  let (ty, p) ← binderDomain [v] d outer
  let (body, bty) ← Elab.term 100000 ((v, ty) :: outer) none m
  if bty != .prop then fail E.type
  -- (the predicate of the set `A` is a term of `outer`: under the member, one further in)
  let mem : Tm := match p with
    | some q => .and (.app (shift 1 0 q) (.loc 0)) body
    | none => body
  -- (a set of relations, of maps, of subsets is a set as one of elements is)
  Elab.ensureSetOf (.fn ty .prop)
  -- (under the set's binder, its argument and the member, the variables of `outer` are two
  -- further out)
  return some ⟨name, .fn ty .prop, some (.lam (.fn ty .prop) .tt (.all ty (.iff (.app (.loc 1) (.loc 0)) (shift 2 1 mem))))⟩

/-- The binders of a noun phrase: one, or two for a complement that introduces its own
object (`a vector space $V$ over a field $K$` binds `K`, then `V`). -/
def nounBinders (np : List Chunk) (outer : Scope) : M (List BindInfo) := do
  if let some b ← setOfSuch np outer then return [b]
  match splitNested np with
  | some (inner, main) =>
    -- (the object bound already, by the phrase before in the same binder: `Let $V$ and $W$
    -- be vector spaces over a field $K$` has one field)
    let innerVar : Option Codes := match inner.getLast? with
      | some (.m [.id v]) => some v
      | _ => none
    if let some v := innerVar then
      if outer.any (·.1 == v) then
        let st0 ← get
        return ← tryCatch (do pure [← nounPhrase main outer]) fun _ => do
          set st0
          pure [← nounPhrase np outer]
    let st0 ← get
    tryCatch (do
        let b1 ← nounPhrase inner outer
        let b2 ← nounPhrase main ((b1.name, b1.ty) :: outer)
        pure [b1, b2]) fun _ => do
      set st0
      pure [← nounPhrase np outer]
  | none => pure [← nounPhrase np outer]

/-- The name with a number below it whose letter is `v0` (`x_0`), where the formulas name the
letter only so (one name, no other number below it, and the letter nowhere alone). -/
def subNameFor (maths : List MT) (v0 : Codes) : Option Codes :=
  let rec subOf : Nat → MT → List Codes
    | 0, _ => []
    | k + 1, m => (match m with
      | .sub (.id b) (.num n) => if b == v0 then [b ++ [95] ++ (Nat.toDigits 10 n).map Char.toNat] else []
      | _ => []) ++ (match m with
        | .sub (.id _) (.num _) => []
        | _ => (mtChildren m).flatMap (subOf k))
  let rec bare : Nat → MT → Bool
    | 0, _ => false
    | k + 1, m => match m with
      | .id b => b == v0
      | .sub (.id _) (.num _) => false
      | _ => (mtChildren m).any (bare k)
  match (maths.flatMap (subOf 64)).eraseDups with
  | [key] => if maths.any (bare 64) then none else some key
  | _ => none

/-- The ends of the intervals that the formulas of a noun phrase name (`[a,b]`, `(a,b]`; `(a,b)`
as the domain of a signature or after `on`, `over`): the left end and the right end. -/
def npIntervalEnds (np : List Chunk) : List (MT × MT) :=
  let rec ends : Nat → Bool → MT → List (MT × MT)
    | 0, _, _ => []
    | f + 1, dom, m =>
      (match m with
        | .interval a b | .ival a b _ _ => [(a, b)]
        | .tuple [a, b] => if dom then [(a, b)] else []
        | _ => []) ++
      (match m with
        | .sig n d c => ends f false n ++ ends f true d ++ ends f false c
        | _ => (mtChildren m).flatMap (ends f false))
  np.zipIdx.flatMap fun (c, i) => match c with
    | .m ts =>
      let dom := i > 0 && (match (np[i - 1]? : Option Chunk) with
        | some (.w w) => w == w!"on" || w == w!"over"
        | _ => false)
      match Math.parseSig ts <|> Math.parseFormula ts with
      | some m => ends 64 dom m
      | none => []
    | _ => []

/-- `nounBinders`; and where a letter that nothing defines stands in a formula of the noun
phrase (`Let $G$ be a graph with $n$ vertices`, `an $n\times n$ matrix`), the letter is a
number bound with it, before it. An end of an interval of the phrase (`a continuous function on
$[a,b]$`, `$f\colon(a,b)\to\mathbb{R}$`) is below the other end, as the notation presupposes. -/
def nounBindersImplicitN (np : List Chunk) : Nat → Scope → M (List BindInfo)
  | 0, outer => nounBinders np outer
  | f + 1, outer => do
    let st0 ← get
    tryCatch (nounBinders np outer) fun e => do
      if e.code != E.undefined && e.code != E.free then throw e
      let v0 := e.detail
      -- (a letter with a number below it, `x_0` in `differentiable at $x_0$`, where the letter
      -- alone is nowhere: the name with its number, one variable)
      let subName := subNameFor (np.filterMap fun c => match c with | .m ts => Math.parseFormula ts | _ => none) v0
      let v := subName.getD v0
      -- (a Latin or Greek letter: `with mean $\mu$ and variance $\sigma^2$`)
      let greek := [w!"alpha", w!"beta", w!"gamma", w!"delta", w!"epsilon", w!"varepsilon", w!"zeta", w!"eta", w!"theta",
        w!"kappa", w!"lambda", w!"mu", w!"nu", w!"xi", w!"rho", w!"sigma", w!"tau", w!"phi", w!"varphi", w!"chi", w!"psi", w!"omega",
        -- (the script letter `\ell`)
        w!"ell"]
      let isGreek := v.head? == some 92 && greek.contains (v.drop 1)
      let single := isGreek || match v with | [c] => (c ≥ 97 && c ≤ 122) || (c ≥ 65 && c ≤ 90) | _ => false
      let inPhrase := np.any fun c => match c with
        | .m ts => ts.contains (.id v) || (isGreek && (ts.contains (.cmd (v.drop 1)) || ts.contains (.id v)))
        | _ => false
      let varOfNoun := np.any fun c => match c with | .m [.id w] => w == v | _ => false
      if subName.isNone && (!single || !inPhrase) || (outer.any (·.1 == v)) then throw e
      -- (not the prime of a `$p$-group`: a prime that the sentence binds, not any number)
      let pGroupLetter := (List.range np.length).any fun i => match (np[i]? : Option Chunk), (np[i + 1]? : Option Chunk), (np[i + 2]? : Option Chunk) with
        | some (.m [.id u]), some (.p 45), some (.w g) => u == v && [w!"group", w!"groups", w!"subgroup", w!"subgroups"].contains g
        | _, _, _ => false
      if pGroupLetter then throw e
      -- (not the noun's own variable: `a graph $n$`)
      if varOfNoun && (np.filter fun c => match c with | .m _ => true | _ => false).length < 2 then throw e
      set st0
      -- (an end of an interval: below the other end, a number or a real variable bound before;
      -- the predicate is stated where the letter is bound, under its own binder)
      let side (m : MT) : Option Tm := match m with
        | .id p => if p == v then some (.loc 0) else
          (outer.findIdx? fun (n, t) => n == p && t == .real).map fun k => Tm.loc (k + 2)
        | .num n => some (.num n)
        | _ => none
      let conds : List Tm := (npIntervalEnds np).filterMap fun (l, r) =>
        let mentions := (match l with | .id p => p == v | _ => false) || (match r with | .id p => p == v | _ => false)
        if !mentions then none else
        match side l, side r with
        | some a, some b => if a == b then none else some (Tm.lt a b)
        | _, _ => none
      let conds := conds.eraseDups
      let bs ← nounBindersImplicitN np f ((v, .real) :: outer)
      pure ((⟨v, .real, if conds.isEmpty then none else some (.lam .real .tt (Elab.conjAll conds))⟩ : BindInfo) :: bs)

/-- The parts of an object that is named with them (`Let $G=(V,E)$ be a graph`, the noun
phrase `@parts $G$ $V$ $E$` after the binder of `G`): each letter is the value of the notion
that the vocabulary names for that part of the objects of `G`'s kind (`Noun.parts`: `V` is
the vertex set of `G`, `E` its edge set), as `let $V$ be the vertex set of $G$` binds it. -/
def partsBinders (g : List MTok) (ps : List (List MTok)) (outer : Scope) : M (List BindInfo) := do
  let some key := Math.parseFormula g >>= Grammar.nameKey | fail E.unsupported
  let some (_, ty) := Elab.lookupLocal outer key | fail E.undefined key
  let V := (← get).vocab
  let shown : Codes := (ps.map fun _ => w!"…").intersperse [44] |>.flatten
  let some n := V.nouns.find? fun n => n.ty == ty && !n.parts.isEmpty
    | fail E.finding (w!"$" ++ key ++ w!"=(" ++ shown ++ w!")$: the vocabulary names no parts for an object of this kind: introduce $" ++ key ++ w!"$ alone, and each part by what it is (let $V$ be the …)")
  if n.parts.length != ps.length then
    let names : Codes := (n.parts.map fun ph => ((ph.filterMap fun i => match i with | .w w => some w | _ => none).takeWhile (· != w!"of")).intersperse [32] |>.flatten).intersperse w!", " |>.flatten
    fail E.finding (w!"$" ++ key ++ w!"=(" ++ shown ++ w!")$: the parts of such an object are the " ++ names)
  let mut out : List BindInfo := []
  for (ph, p) in n.parts.zip ps do
    let cs : List Chunk := ph.filterMap fun i => match i with
      | .w w => some (Chunk.w w)
      | .v => some (Chunk.m g)
      | .m toks => some (Chunk.m toks)
      | .f _ => none
    let sc : Scope := (out.map fun b => (b.name, b.ty)).reverse ++ outer
    out := out ++ [← nounPhrase ([.w w!"@the"] ++ cs ++ [.m p]) sc]
  pure out

def nounBindersImplicitCore (np : List Chunk) (outer : Scope) : M (List BindInfo) := do
  -- `a field $K$ of characteristic $p>0$`: a parameter with its bound, after the noun's
  -- variable: the letter, bound with the bound before the object
  let firstM := np.findIdx? fun c => match c with | .m _ => true | _ => false
  let hit : Option (Nat × Codes × MT) := match firstM with
    | none => none
    | some i0 => (np.zipIdx.filterMap fun (c, i) =>
        if i ≤ i0 then none else
        match c, np[i - 1]? with
        | .m ts, some (.w w) =>
          -- (a condition, `with $n\ge1$`, is not a slot; `with $n\ge3$ vertices` is)
          let slotAfter := match np[i + 1]? with
            | some (.w x) => w == w!"with" && ![w!"and", w!"for", w!"then", w!"where", w!"such", w!"if"].contains x
            | _ => false
          if [w!"with", w!"that", w!"and", w!"where", w!"satisfying"].contains w && !slotAfter then none else
          -- (nor the binder of a condition, `with $f'(x)>0$ for all $x\in I$`)
          if [w!"all", w!"every", w!"each", w!"any"].contains w then none else
          -- (nor the indices of a family, `indexed by $i\in I$`, which the family binds)
          if w == w!"by" && (match np[i - 2]? with | some (.w x) => x == w!"indexed" | _ => false) then none else
          match Math.parseFormula ts with
          | some m@(.chain (.id v) [(_, _)]) =>
            -- (nor a condition on the object's own variable)
            if np.any (fun c => match c with | .m [.id u] => u == v | _ => false) then none else some (i, v, m)
          | _ => none
        | _, _ => none).head?
  match hit with
  | some (i, v, cond) =>
    if (Elab.lookupLocal outer v).isSome || (← Elab.lookupGlob v).isSome then nounBindersImplicitN np 3 outer else
    let (p, pty) ← Elab.term 100000 ((v, .real) :: outer) none cond
    if pty != .prop then fail E.type
    let np' := np.set i (.m [.id v])
    let bs ← nounBindersImplicitN np' 3 ((v, .real) :: outer)
    pure ((⟨v, .real, some (.lam .real .tt (shift 1 0 p))⟩ : BindInfo) :: bs)
  | none => nounBindersImplicitN np 3 outer

/-- `a graph $G$ with vertex set $V$`, `… with vertex set $V$ and edge set $E$`: letters
after the object's own for notions of it. The end of a noun phrase `with NAME $X$ [and NAME
$Y$]`, where the vocabulary has the notions `NAME of $v$` and the letters are new: the
phrase without it, the object's letter, and the names with their letters. -/
def withNotionsSplit (V : Vocab) (np : List Chunk) (outer : Scope) :
    Option (List Chunk × List MTok × List (List Codes × List MTok)) := do
  let isName (ts : List MTok) : Bool := match ts with | [.id _] | [.cmd _] => true | _ => Grammar.subName ts
  let i ← (List.range np.length).reverse.find? fun i => match (np[i]? : Option Chunk) with
    | some (.w w) => w == w!"with"
    | _ => false
  let head := np.take i
  -- (the object's letter: the first formula of the phrase, a name)
  let g ← head.findSome? fun c => match c with | .m ts => some ts | _ => none
  if !isName g then none
  let rec items : Nat → List Chunk → List (List Codes × List MTok) → Option (List (List Codes × List MTok))
    | 0, _, _ => none
    | f + 1, cs, acc =>
      let ws := cs.takeWhile fun (c : Chunk) => match c with | .w w => w != w!"and" | _ => false
      match cs.drop ws.length with
      | .m x :: rest =>
        let name := ws.filterMap fun (c : Chunk) => match c with | .w w => some w | _ => none
        if name.isEmpty || !isName x then none else
        let acc := acc ++ [(name, x)]
        match rest with
        | [] => some acc
        | .w a :: rest' => if a == w!"and" then items f rest' acc else none
        | _ => none
      | _ => none
  let its ← items 4 (np.drop (i + 1)) []
  let key (ts : List MTok) : Option Codes := Math.parseFormula ts >>= Grammar.nameKey
  let gk ← key g
  let ks ← its.mapM fun (_, x) => key x
  if ks.any (fun k => k == gk || (Elab.lookupLocal outer k).isSome) || ks.eraseDups.length != ks.length then none
  -- (each name is a notion of one object: `vertex set of $v$`)
  if !(its.all fun (name, _) => V.notions.any fun n => n.name == name.map PItem.w ++ [.w w!"of", .v]) then none
  some (head, g, its)

/-- The binders of a noun phrase (`nounBindersImplicitCore`); of `@parts $G$ $V$ $E$`, the
parts of `G` (`partsBinders`); and, where the phrase is not read as it stands, of a phrase
that ends with letters for notions of its object (`withNotionsSplit`): the object, then each
letter as `let $V$ be the vertex set of $G$` binds it. -/
def nounBindersImplicit (np : List Chunk) (outer : Scope) : M (List BindInfo) := do
  if let some b ← setOfSuch np outer then return [b]
  if let .w pw :: .m g :: ps := np then
    if pw == w!"@parts" then
      return ← partsBinders g (ps.filterMap fun c => match c with | .m ts => some ts | _ => none) outer
  let st0 ← get
  tryCatch (nounBindersImplicitCore np outer) fun e => do
    let some (head, g, its) := withNotionsSplit st0.vocab np outer | throw e
    set st0
    -- (a letter that the article has defined is that object, not a new one)
    for (_, x) in its do
      if let some k := Math.parseFormula x >>= Grammar.nameKey then
        if (← Elab.lookupGlob k).isSome then throw e
    tryCatch (do
        let mut out ← nounBindersImplicitCore head outer
        for (name, x) in its do
          let sc : Scope := (out.map fun b => (b.name, b.ty)).reverse ++ outer
          out := out ++ [← nounPhrase ([.w w!"@the"] ++ name.map Chunk.w ++ [.w w!"of", .m g, .m x]) sc]
        pure out) fun _ => do
      set st0
      throw e

/-- The products `$A\times B$` that a formula writes, each as its two factors, the inner ones
first. -/
def productNodes : Nat → MT → List (MT × MT)
  | 0, _ => []
  | f + 1, m =>
    let inner := (mtChildren m).flatMap (productNodes f)
    match m with
    | .app (.id t) [a, b] => if t == w!"\\times" then inner ++ [(a, b)] else inner
    | _ => inner

/-- A new type that is the product of the types `ta` and `tb`: its binder. The type has the
class of the vocabulary's projections and pairing at the two types, and the binder says that
the three make it the product (`Vocab.constIncl`: the constants by their roles). The
translator states it as Lean's product. None in a vocabulary without these constants. -/
def newProduct (ta tb : Ty) : M (Option BindInfo) := do
  let some (cF, cS, cM, cP) ← Elab.pairConsts | return none
  let V := (← get).vocab
  let some tc := ((V.needs cF).head?.bind (·.conApp)).map (·.1) | return none
  -- (its name has the names of the two types, for the findings)
  let nameOf (t : Ty) : M Codes := do
    match t with
    | .tvar k => pure ((((← get).tyVars[k]?).map fun (e : Codes × List Ty) => match e.1 with
        | 92 :: 64 :: 80 :: a => [40] ++ a ++ [41]
        | nm => nm).getD [63])
    | .real => pure w!"\\mathbb{R}"
    | _ => pure [63]
  let name : Codes := w!"\\@P" ++ (← nameOf ta) ++ w!"\\times " ++ (← nameOf tb)
  let cls : Ty := .tapp (.tapp (.tapp (.tcon tc) ta) tb) (.par 0)
  -- (with the structures that the product has from its factors, `Elab.inducedOnProduct`)
  let induced ← Elab.inducedOnProduct ta tb
  -- (of two categories, their product category: its classes, and the statement of the role
  -- `product category` about the two projections, `Elab.prodCatClasses`)
  let pcat ← Elab.prodCatClasses ta tb
  let pcls : List Ty := (pcat.map (·.1)).getD []
  let k ← Elab.bindType name ([cls] ++ induced.map (·.1) ++ pcls)
  let P := Ty.tvar k
  Elab.ensureMaps (.fn P ta)
  Elab.ensureMaps (.fn P tb)
  -- (the entries of four types about the product, its factors and a fourth type that the
  -- article has tied to both factors, `Elab.ensureProductFours`)
  Elab.ensureProductFours P ta tb
  if pcat.isSome then Elab.ensureProdCatEntries P ta tb
  let c (i : Nat) : Tm := .constAt i [P, ta, tb]
  let says : List Tm := induced.flatMap fun ((ic, i, both) : Ty × Nat × Bool) =>
    [Tm.inst (ic.instPars [P])] ++
      (if both then [Tm.app (.app (.constAt i [P, ta, tb]) (c cF)) (c cS)]
       else [Tm.app (.constAt i [P, ta]) (c cF), Tm.app (.constAt i [P, tb]) (c cS)])
  let says : List Tm := says ++ pcls.map (fun t => Tm.inst (t.instPars [P])) ++ (match pcat with
    | some (_, cH) => [Tm.app (.app (c cH) (c cF)) (c cS)]
    | none => [])
  pure (some ⟨name, .kind k, some (.lam (.kind k) .tt
    (says.foldl Tm.and (.and (.inst (cls.instPars [P])) (.app (.app (.app (c cP) (c cF)) (c cS)) (c cM)))))⟩)

/-- The binders of the products that the formulas `ms` write and that the binders `known` do
not have yet: of two types, or of two sets of objects, at least one of them a type of the
article (a product of sets of numbers is the core's). Each factor is read in the scope of
`known` and of the products bound before it, so a product of a product is bound after it.
A product of three without parentheses is not read: its elements are pairs of a pair and an
object or of an object and a pair, and the printed text does not say which. -/
def ensureProducts (ms : List MT) (known : List BindInfo) : M (List BindInfo) := do
  let nodes := ms.flatMap (productNodes 32)
  if nodes.isEmpty || (← Elab.pairConsts).isNone then return []
  let mut out : List BindInfo := []
  for (a, b) in nodes do
    let sc : Scope := ((known ++ out).map fun (b : BindInfo) => (b.name, b.ty)).reverse
    let st0 ← get
    let tys : Option (Ty × Ty) ← tryCatch (do
        let (ta, _) ← domainOf false a sc
        let (tb, _) ← domainOf false b sc
        pure (some (ta, tb))) fun _ => pure none
    set st0
    if let some (ta, tb) := tys then
      if ta.bound || tb.bound then
        -- (a product of a product, in a sentence that writes three factors in a row)
        let isProd (m : MT) : Bool := match m with
          | .app (.id t) [_, _] => t == w!"\\times"
          | _ => false
        if (isProd a || isProd b) && (← get).timesChained then
          fail E.finding w!"a product of three sets is written with parentheses, which say what its elements are: pairs of a pair and an object, $(X\\times Y)\\times Z$, or of an object and a pair, $X\\times (Y\\times Z)$"
        if (← Elab.productIn sc ta tb).isNone then
          if let some bi ← newProduct ta tb then out := out ++ [bi]
  pure out

/-- The tensor products `$M\otimes_R N$` and the pure tensors `$m\otimes n$` that a formula
writes, each as its two sides and the ring of its subscript (where it is written), the inner
ones first. -/
def tensorNodes : Nat → MT → List (MT × MT × Option MT)
  | 0, _ => []
  | f + 1, m =>
    let inner := (mtChildren m).flatMap (tensorNodes f)
    match m with
    | .app (.id t) [a, b] => if t == w!"\\otimes" then inner ++ [(a, b, none)] else inner
    | .app (.id t) [a, b, r] => if t == w!"\\otimes" then inner ++ [(a, b, some r)] else inner
    | _ => inner

/-- A new type that is the tensor product of the modules `tm` and `tn` over the commutative ring
`tr` (`$M\otimes_R N$`): its binder. The type has the structures that the statement of the role
`tensor` asks of it (an additive group, a module over `tr`) and the class of the tensor products
at the three (`Leanify.Types.MNTensorOf R M N T`: linear maps to and from Mathlib's `M ⊗[R] N`),
and the binder says that it is the tensor product (the constant of the role `tensor`: the two
maps are inverse to each other), which the translator states as Mathlib's `M ⊗[R] N` itself
(`Translate.builtTensor`). The entries of the vocabulary about tensor products are read at it
(`Elab.ensureTensorEntries`). Where the factors are algebras over the ring (`A ⊗_R B`), or the
first is (`A ⊗_R M`), the type has the structures that the roles `tensor algebra` (a ring, an
algebra over `R`) and `tensor base change` (a module over `A`) ask of it, and the binder says
their statements too (the maps to and from `A ⊗[R] B` are multiplicative, `A`-linear), which the
translator states as Mathlib's instances on `A ⊗[R] B`. None in a vocabulary without these
constants. -/
def newTensor (tr tm tn : Ty) : M (Option BindInfo) := do
  let some (cT, _) ← Elab.tensorConsts | return none
  let some tc ← Elab.tensorClass | return none
  let V := (← get).vocab
  -- (its name has the names of the three types, for the findings)
  let nameOf (t : Ty) : M Codes := do
    match t with
    | .tvar k => pure ((((← get).tyVars[k]?).map fun (e : Codes × List Ty) => match e.1 with
        | 92 :: 64 :: _ :: a => [40] ++ a ++ [41]
        | nm => nm).getD [63])
    | _ => pure [63]
  let name : Codes := w!"\\@T" ++ (← nameOf tm) ++ w!"\\otimes_{" ++ (← nameOf tr) ++ w!"} " ++ (← nameOf tn)
  let ns := V.needs cT
  let onT (c : Nat) : List Ty := ((V.needs c).filter fun x =>
    x.hasParAt 0 && (x.conApp.map (·.1)) != some tc).map (Ty.instPars [.par 0, tr, tm, tn])
  -- (more structure where the factors have it: the statements of the roles `tensor algebra`
  -- (`A ⊗ B` of two algebras is an algebra) and `tensor base change` (`A ⊗ M` of an algebra
  -- `A` and a module is a module over `A`), each where the classes that it needs of the ring
  -- and of the factors are those of the article)
  let classes := (← get).tyVars.map (·.2)
  let around := V.classesAt classes tr ++ V.classesAt classes tm ++ V.classesAt classes tn
  let extra : List Nat := ([w!"tensor algebra", w!"tensor base change"].filterMap fun r =>
    V.role? r).filter fun c =>
      ((V.needs c).filter fun x => !x.hasParAt 0).all fun x =>
        V.givesClass around (x.instPars [.par 0, tr, tm, tn])
  -- (the classes of the tensor product: those of the roles, without one that another gives,
  -- so that the type has one addition: a ring, not a ring and an additive group)
  -- (and the role `tensor tower`: `M ⊗_R N` of a module `M` over `R` and over an algebra `A`
  -- over `R` whose binder states that the scalars are compatible, a property of `M` over the
  -- two (`a module $M$ over $A$ and over $R$ with compatible scalars`, Mathlib `IsScalarTower R
  -- A M`), is a module over `A`: where one such `A` is stated and the classes that the role
  -- needs of the five types are the article's, the type has the classes that it gives `T`)
  let propsM : List Ty ← match tm with
    | .tvar km => Elab.propsOf km
    | _ => pure []
  let towerRole : Option Nat := V.role? w!"tensor tower"
  let towerAs : List Ty := (propsM.filterMap fun p => match p.conApp with
    | some (_, [r', a, m']) => if r' == tr && m' == tm && a != tr && a.bound then some a else none
    | _ => none).eraseDups
  let tower : Option (Nat × Ty) := match towerRole, towerAs with
    | some c, [ta] =>
      -- (of the second factor only what the tensor product asks: the ring itself is a module
      -- over itself, `M ⊗_R R`, as in `Elab.tensorFactorsOk`)
      if ((V.needs c).filter fun x => !x.hasParAt 0 && !(tn == tr && x.hasParAt 3)).all fun x =>
          V.givesClass (around ++ V.classesAt classes ta ++ propsM) (x.instPars [.par 0, tr, tm, tn, ta]) then
        some (c, ta) else none
    | _, _ => none
  let onTower : List Ty := match tower with
    | some (c, ta) => ((V.needs c).filter fun x =>
        x.hasParAt 0 && (x.conApp.map (·.1)) != some tc).map (Ty.instPars [.par 0, tr, tm, tn, ta])
    | none => []
  let all := (ns.filter fun c => c.hasParAt 0 && (c.conApp.map (·.1)) != some tc).map
    (Ty.instPars [.par 0, tr, tm, tn]) ++ extra.flatMap onT ++ onTower
  let all := all.eraseDups
  let own : List Ty := all.filter fun x => !V.givesClass (all.filter (· != x)) x
  let cls : Ty := .tapp (.tapp (.tapp (.tapp (.tcon tc) tr) tm) tn) (.par 0)
  let k ← Elab.bindType name (own ++ [cls])
  let T := Ty.tvar k
  -- (a module over the ring, as a module that a binder states: the notation between the two,
  -- `rt` of a scalar and an element, is read from here on)
  for c in own.map (Ty.instPars [T]) do
    if let some (j, [s, _]) := c.conApp then
      if ((V.tycon? j).map (·.args)) == some [.par 1] && s != T then
        Elab.ensureMaps (.fn T s)
  Elab.ensureTensorEntries k
  let says : List Tm := (own ++ [cls]).map fun c => Tm.inst (c.instPars [T])
  let stmt := extra.foldl (fun acc c => Tm.and acc (.constAt c [T, tr, tm, tn])) (.constAt cT [T, tr, tm, tn])
  let stmt := match tower with
    | some (c, ta) => Tm.and stmt (.constAt c [T, tr, tm, tn, ta])
    | none => stmt
  pure (some ⟨name, .kind k, some (.lam (.kind k) .tt (says.foldr Tm.and stmt))⟩)

/-- The binders of the tensor products that the formulas `ms` write and that the binders `known`
do not have yet (`newTensor`): `$M\otimes_R N$` of two modules over the ring `R` (the ring of
the subscript; without it, the one ring over which both are modules), and `$m\otimes n$` of two
elements, of their modules. A side that is no type of the article or element of one, or two
modules that are no modules over the ring, bind nothing. Each is read in the scope of `known`
and of the tensor products bound before it, so a tensor product of a tensor product is bound
after it. -/
def ensureTensors (ms : List MT) (known : List BindInfo) : M (List BindInfo) := do
  let nodes := ms.flatMap (tensorNodes 32)
  if nodes.isEmpty || (← Elab.tensorConsts).isNone then return []
  let mut out : List BindInfo := []
  for (a, b, r?) in nodes do
    let sc : Scope := ((known ++ out).map fun (b : BindInfo) => (b.name, b.ty)).reverse
    let st0 ← get
    -- (a side: a type of the article, all of it (`true`), or an element of one)
    let side (x : MT) : M (Option (Ty × Bool)) := do
      let (t, ty) ← Elab.term 100000 sc none x
      match t, ty with
      | .lam (.tvar k) .tt .tt, .fn (.tvar k') .prop => pure (if k == k' then some (.tvar k, true) else none)
      | _, .tvar k => pure (some (.tvar k, false))
      | _, _ => pure none
    let tys : Option (Ty × Ty × Option Ty) ← tryCatch (do
        let some (ta, wa) ← side a | pure none
        let some (tb, wb) ← side b | pure none
        if wa != wb then return none
        match r? with
        | some r =>
          let some (tr, true) ← side r | pure none
          pure (some (ta, tb, some tr))
        | none => pure (some (ta, tb, none))) fun _ => pure none
    set st0
    if let some (ta, tb, tr?) := tys then
      let rings ← match tr? with
        | some tr => pure [tr]
        | none => do
          let ra ← Elab.tensorRingsOf ta
          let rb ← Elab.tensorRingsOf tb
          pure (ra.filter rb.contains)
      if let [tr] := rings then
        if ← Elab.tensorFactorsOk tr ta tb then
          if (← Elab.tensorIn sc (some tr) ta tb).isNone then
            if let some bi ← newTensor tr ta tb then out := out ++ [bi]
  pure out

/-- The disjoint unions `$\bigsqcup_{i\in I}A_i$` of a family letter over an index letter that a
formula writes (`Elab.sigmaParts`), the inner ones first. -/
def sigmaNodes : Nat → MT → List (Codes × Codes)
  | 0, _ => []
  | f + 1, m => (mtChildren m).flatMap (sigmaNodes f) ++ (Elab.sigmaParts m).toList

/-- A new type that is the disjoint union `$\bigsqcup_{i\in I}A_i$` of the family `fam` of
subsets of the type `tx` indexed by the type `ti`: its binder, under the name `name`
(`Elab.sigmaName`). The type has the classes that the statement of the role `sigma` asks of it
(a family of types over `I` given as one type, `Leanify.Types.TypeFamilyOf I S`, and a map into
`X`, the constant of the role `sigma value`), and the binder says that it is the disjoint union
(the statement of the role `sigma`: the map `z ↦ (i, x)` of an element to its index and its
value is injective, and its values are the pairs with `x ∈ A_i`), which the translator states
as Mathlib's `Σ i, ↥(A i)` itself (`Translate.builtDomain`). None in a vocabulary without these
constants. -/
def newSigma (ti tx : Ty) (fam : Tm) (name : Codes) : M (Option BindInfo) := do
  let some (cS, cV) ← Elab.sigmaConsts | return none
  let V := (← get).vocab
  let own : List Ty := ((V.needs cS).filter (·.hasParAt 0)).map (Ty.instPars [.par 0, ti, tx])
  let k ← Elab.bindType name own
  let S := Ty.tvar k
  -- (the entries about it are those of maps from it to the indices and to `X`, read for the
  -- three: the index of an element, its element of `X`)
  Elab.ensureMaps (.fn S ti)
  Elab.ensureMaps (.fn S tx)
  let says : List Tm := own.map fun c => Tm.inst (c.instPars [S])
  -- (the family, a term of the scope before the binder: the predicate is applied to the type
  -- where it is bound, so it is shifted past the type and its own argument)
  let stmt : Tm := .app (.app (.constAt cS [S, ti, tx]) (.constAt cV [S, ti, tx])) (shift 2 0 fam)
  pure (some ⟨name, .kind k, some (.lam (.kind k) .tt (says.foldr Tm.and stmt))⟩)

/-- The binders of the disjoint unions that the formulas `ms` write and that the binders `known`
do not have yet (`newSigma`): `$\bigsqcup_{i\in I}A_i$` of a family `(A_i)_{i\in I}` of subsets
of a type `X` of the article over a type `I` of the article. Another family, or an index set that
is no type of the article, binds nothing. -/
def ensureSigmas (ms : List MT) (known : List BindInfo) : M (List BindInfo) := do
  let nodes := (ms.flatMap (sigmaNodes 32)).eraseDups
  if nodes.isEmpty || (← Elab.sigmaConsts).isNone then return []
  let mut out : List BindInfo := []
  for (a, i) in nodes do
    let sc : Scope := ((known ++ out).map fun (b : BindInfo) => (b.name, b.ty)).reverse
    if (← Elab.sigmaIn sc a i).isSome then continue
    let st0 ← get
    let r : Option (Ty × Ty × Tm) ← tryCatch (do
        let (it, ity) ← Elab.term 100000 sc none (.id i)
        let (ft, fty) ← Elab.term 100000 sc none (.id a)
        match it, ity, fty with
        | .lam (.tvar k) .tt .tt, .fn (.tvar k') .prop, .fn (.tvar ki) (.fn (.tvar kx) .prop) =>
          pure (if k == k' && ki == k then some (.tvar k, .tvar kx, ft) else none)
        | _, _, _ => pure none) fun _ => pure none
    set st0
    if let some (ti, tx, ft) := r then
      if let some bi ← newSigma ti tx ft (Elab.sigmaName a i) then out := out ++ [bi]
  pure out

/-- The bases of the superscripts `^{\mathrm{op}}` in a formula (`C` of `C^{\mathrm{op}}`), the
innermost first. -/
def oppositeNodes : Nat → MT → List MT
  | 0, _ => []
  | f + 1, m =>
    let inner := (mtChildren m).flatMap (oppositeNodes f)
    match m with
    | .sup b e => if Elab.isOpSup e then inner ++ [b] else inner
    | _ => inner

/-- A new type that is the opposite of the category `tc` (`$C^{\mathrm{op}}$`): its binder. The
type has the classes that the class of opposites asks of it (a category) and that class at `tc`
(`Leanify.Types.UOppositeOf C`), and the binder says that it is the opposite (the constant of the
role `opposite`, `Vocab.constIncl`), which the translator states as Mathlib's `Cᵒᵖ`
(`Translate.builtOpposite`). None in a vocabulary without these constants, or of a type that is
no category. -/
def newOpposite (tc : Ty) : M (Option BindInfo) := do
  let .tvar k := tc | return none
  let some (_, _, cH, _, _, _) ← Elab.oppositeConsts | return none
  let some oc ← Elab.oppositeClass | return none
  let V := (← get).vocab
  let some tcon := V.tycon? oc | return none
  -- (only of a type with what the class asks of the category it is the opposite of)
  let have_ ← Elab.classesOf k
  unless tcon.argNeeds.all (fun c => V.givesClass have_ (Ty.tapp (.tcon c) tc)) do return none
  let nm : Codes := (((← get).tyVars[k]?).map (·.1)).getD [63]
  let name : Codes := w!"\\@O" ++ nm
  let cls : Ty := .tapp (.tapp (.tcon oc) tc) (.par 0)
  let own : List Ty := tcon.needs.map fun c => Ty.tapp (.tcon c) (.par 0)
  let n ← Elab.bindType name (own ++ [cls])
  let O := Ty.tvar n
  -- (the maps between the two, `op` and `unop`, are entries of the two types)
  Elab.ensureMaps (.fn O tc)
  Elab.ensureMaps (.fn tc O)
  let says : List Tm := (own ++ [cls]).map fun c => Tm.inst (c.instPars [O])
  pure (some ⟨name, .kind n, some (.lam (.kind n) .tt (says.foldr Tm.and (.constAt cH [O, tc])))⟩)

/-- The arguments of the formulas `\mathrm{Fun}(D,E)` in a formula (`\operatorname{Fun}(D,E)`), the
innermost first. -/
def functorCatNodes : Nat → MT → List (MT × MT)
  | 0, _ => []
  | f + 1, m =>
    let inner := (mtChildren m).flatMap (functorCatNodes f)
    match m with
    | .app (.id n) [d, e] => if n == w!"Fun" then inner ++ [(d, e)] else inner
    | _ => inner

/-- A new type that is the category of the functors from the category `td` to the category `te`
(`$\mathrm{Fun}(D,E)$`): its binder. The type has the classes that the class of such categories
asks of it (a category) and that class at `td` and `te` (`Leanify.Types.VZFunctorCatOf D E`), and the
binder says that it is that category (the constant of the role `functor category`,
`Vocab.constIncl`), which the translator states as Mathlib's `D ⥤ E`
(`Translate.builtFunctorCat`). The entries about it are read at it and at the two categories
(`Elab.ensureFunctorCatEntries`). None in a vocabulary without these constants, or of types
that are no categories. -/
def newFunctorCat (td te : Ty) : M (Option BindInfo) := do
  let (.tvar kd, .tvar ke) := (td, te) | return none
  let some cH ← Elab.functorCatConst | return none
  let some fc ← Elab.functorCatClass | return none
  let V := (← get).vocab
  let some tcon := V.tycon? fc | return none
  -- (only of types with what the class asks of the two categories)
  let hd ← Elab.classesOf kd
  let he ← Elab.classesOf ke
  unless tcon.argNeeds.all (fun c => V.givesClass hd (Ty.tapp (.tcon c) td) && V.givesClass he (Ty.tapp (.tcon c) te)) do
    return none
  let nm (k : Nat) : M Codes := do pure ((((← get).tyVars[k]?).map (·.1)).getD [63])
  let name : Codes := w!"\\@F\\mathrm{Fun}(" ++ (← nm kd) ++ w!"," ++ (← nm ke) ++ w!")"
  let cls : Ty := .tapp (.tapp (.tapp (.tcon fc) td) te) (.par 0)
  let own : List Ty := tcon.needs.map fun c => Ty.tapp (.tcon c) (.par 0)
  let n ← Elab.bindType name (own ++ [cls])
  let O := Ty.tvar n
  Elab.ensureFunctorCatEntries O td te
  let says : List Tm := (own ++ [cls]).map fun c => Tm.inst (c.instPars [O])
  pure (some ⟨name, .kind n, some (.lam (.kind n) .tt (says.foldr Tm.and (.constAt cH [O, td, te])))⟩)

/-- The binders of the categories of functors that the formulas `ms` write
(`$\mathrm{Fun}(D,E)$`) and that the binders `known` do not have yet (`newFunctorCat`), each read
in the scope of `known` and of those bound before it: `\mathrm{Fun}(C,\mathrm{Fun}(D,E))` after
`\mathrm{Fun}(D,E)`. The two categories are letters that the scope binds as types, or formulas
that name all of a type bound before (an opposite, another category of functors). -/
def ensureFunctorCats (ms : List MT) (known : List BindInfo) : M (List BindInfo) := do
  let nodes := ms.flatMap (functorCatNodes 32)
  if nodes.isEmpty || (← Elab.functorCatClass).isNone then return []
  let mut out : List BindInfo := []
  for (a, b) in nodes do
    let sc : Scope := ((known ++ out).map fun (b : BindInfo) => (b.name, b.ty)).reverse
    let st0 ← get
    let d ← Elab.wholeTypeOf (Elab.term 100000) sc none a
    let e ← Elab.wholeTypeOf (Elab.term 100000) sc none b
    set st0
    if let (some d, some e) := (d, e) then
      if (← Elab.functorCatIn sc d e).isNone then
        if let some bi ← newFunctorCat d e then out := out ++ [bi]
  pure out

/-- The binders of the opposites of categories that the formulas `ms` write and that the binders
`known` do not have yet (`newOpposite`), each read in the scope of `known` and of the opposites
bound before it: the opposite of an opposite after it. -/
def ensureOpposites (ms : List MT) (known : List BindInfo) : M (List BindInfo) := do
  let nodes := ms.flatMap (oppositeNodes 32)
  if nodes.isEmpty || (← Elab.oppositeConsts).isNone then return []
  let mut out : List BindInfo := []
  for b in nodes do
    let sc : Scope := ((known ++ out).map fun (b : BindInfo) => (b.name, b.ty)).reverse
    -- (the categories whose opposites the formula names: a letter that the scope binds as a
    -- type, or the whole of an opposite bound before, `(C^{\mathrm{op}})^{\mathrm{op}}`; the
    -- category of an object or a morphism (`X^{\mathrm{op}}`), the two of a functor
    -- (`F^{\mathrm{op}}`), where it is no opposite itself: of an object of an opposite,
    -- `^{\mathrm{op}}` is the object of the category it is the opposite of)
    let st0 ← get
    let plain (k : Nat) : M (List Ty) := do
      if (← Elab.oppositeOf k).isSome then pure [] else pure [Ty.tvar k]
    let tys : List Ty ← tryCatch (do
        if let .id n := b then
          if let some (_, .kind k) := Elab.lookupLocal sc n then return [Ty.tvar k]
        let (t, ty) ← Elab.term 100000 sc none b
        match t, ty with
        | .lam (.tvar k) .tt .tt, .fn (.tvar _) .prop => pure [Ty.tvar k]
        | _, .tvar k => plain k
        | _, .tapp (.tcon _) (.tvar k) => plain k
        | _, .tapp (.tapp (.tcon _) (.tvar a)) (.tvar c) => pure ((← plain a) ++ (← plain c))
        | _, _ => pure []) fun _ => pure []
    set st0
    for tc in tys do
      let sc : Scope := ((known ++ out).map fun (b : BindInfo) => (b.name, b.ty)).reverse
      if (← Elab.oppositeIn sc tc).isNone then
        if let some bi ← newOpposite tc then out := out ++ [bi]
  pure out

/-- The two sides of the slashes in a formula (`C` and `X` of `C/X`), the innermost first. -/
def sliceNodes : Nat → MT → List (MT × MT)
  | 0, _ => []
  | f + 1, m =>
    let inner := (mtChildren m).flatMap (sliceNodes f)
    match m with
    | .div a b => inner ++ [(a, b)]
    | _ => inner

/-- A new type that is the slice category of the category `tc` (the letter `cn`) over its object
with the letter `xn`, the term `x` of the scope (`$C/X$`; `under`: the coslice category `$X/C$`): its
binder. The type has the classes that the class of slice categories asks of it (a category) and that
class at `tc` (`Leanify.Types.OYOverOf C`, whose data are the base and functors to and from
Mathlib's `Over base`), and the binder says that it is the slice category over `x` (the constant of
the role `over`, `Vocab.constIncl`), which the translator states as Mathlib's `Over X`
(`Translate.builtSlice`). None in a vocabulary without these constants, or of a type that is no
category. The entries about a slice category and its category, and about two slice categories, are
read at it (`Elab.ensureSliceTuples`). -/
def newSlice (under : Bool) (tc : Ty) (cn xn : Codes) (x : Tm) : M (Option BindInfo) := do
  let .tvar k := tc | return none
  let some (cH, oc) ← Elab.sliceRole under | return none
  let V := (← get).vocab
  let some tcon := V.tycon? oc | return none
  -- (only of a type with what the class asks of the category it is the slice category of)
  let have_ ← Elab.classesOf k
  unless tcon.argNeeds.all (fun c => V.givesClass have_ (Ty.tapp (.tcon c) tc)) do return none
  let name := Elab.sliceName under cn xn
  let cls : Ty := .tapp (.tapp (.tcon oc) tc) (.par 0)
  let own : List Ty := tcon.needs.map fun c => Ty.tapp (.tcon c) (.par 0)
  let n ← Elab.bindType name (own ++ [cls])
  let O := Ty.tvar n
  Elab.ensureMaps (.fn O tc)
  Elab.ensureMaps (.fn tc O)
  Elab.ensureSliceTuples n
  let says : List Tm := (own ++ [cls]).map fun c => Tm.inst (c.instPars [O])
  -- (the predicate of a binder is applied under the binder, `wrap`: `x` is two binders further out)
  pure (some ⟨name, .kind n, some (.lam (.kind n) .tt (says.foldr Tm.and (.app (.constAt cH [O, tc]) (shift 2 0 x))))⟩)

/-- The binders of the slice and coslice categories that the formulas `ms` write (`$C/X$`, `$X/C$`,
of a letter that the scope binds as a category and a letter that it binds as an object of it) and
that the binders `known` do not have yet (`newSlice`). -/
def ensureSlices (ms : List MT) (known : List BindInfo) : M (List BindInfo) := do
  let nodes := ms.flatMap (sliceNodes 32)
  if nodes.isEmpty then return []
  if (← Elab.sliceRole false).isNone && (← Elab.sliceRole true).isNone then return []
  let mut out : List BindInfo := []
  for (a, b) in nodes do
    let sc : Scope := ((known ++ out).map fun (b : BindInfo) => (b.name, b.ty)).reverse
    let (.id an, .id bn) := (a, b) | continue
    match Elab.lookupLocal sc an, Elab.lookupLocal sc bn with
    | some (_, .kind k), some (j, .tvar k') =>
      if k == k' && (← Elab.sliceIn sc false (.tvar k) an bn).isNone then
        if let some bi ← newSlice false (.tvar k) an bn (.loc j) then out := out ++ [bi]
    | some (j, .tvar k'), some (_, .kind k) =>
      if k == k' && (← Elab.sliceIn sc true (.tvar k) bn an).isNone then
        if let some bi ← newSlice true (.tvar k) bn an (.loc j) then out := out ++ [bi]
    | _, _ => pure ()
  pure out

/-- The operator names applied to one letter in a formula (`Arr` and `C` of `$\mathrm{Arr}(C)$`), the
innermost first. -/
def builtNodes : Nat → MT → List (Codes × Codes)
  | 0, _ => []
  | f + 1, m =>
    let inner := (mtChildren m).flatMap (builtNodes f)
    match m with
    | .app (.id nm) [.id a] => inner ++ [(nm, a)]
    | _ => inner

/-- A new type that the vocabulary builds from the category `tc` by its role `built:N`
(`$\mathrm{N}(C)$`, the letter `a`), or from the object `x` of `tc` with the letter `a`
(`$\mathrm{N}(X)$`): its binder. The type has the classes that the class of the role asks of it and
that class at `tc` (`Leanify.Types.OXArrowOf C`, whose data are functors to and from Mathlib's type),
and the binder says that it is the type that `N` builds (the constant of the role), which the
translator states as Mathlib's type (`Translate.builtNamed`). None in a vocabulary without the role, or
of a type that does not have what the class asks. The entries about the type and its category, and
about two such types, are read at it (`Elab.ensureBuiltTuples`). -/
def newBuilt (nm : Codes) (tc : Ty) (a : Codes) (x : Option Tm) : M (Option BindInfo) := do
  let .tvar k := tc | return none
  let some (cH, oc, _) ← Elab.builtRole nm | return none
  let V := (← get).vocab
  let some tcon := V.tycon? oc | return none
  -- (only of a type with what the class asks of the category it is built from)
  let have_ ← Elab.classesOf k
  unless tcon.argNeeds.all (fun c => V.givesClass have_ (Ty.tapp (.tcon c) tc)) do return none
  let name := Elab.builtName nm a
  let cls : Ty := .tapp (.tapp (.tcon oc) tc) (.par 0)
  let own : List Ty := tcon.needs.map fun c => Ty.tapp (.tcon c) (.par 0)
  let n ← Elab.bindType name (own ++ [cls])
  let O := Ty.tvar n
  Elab.ensureMaps (.fn O tc)
  Elab.ensureMaps (.fn tc O)
  Elab.ensureBuiltTuples n
  let says : List Tm := (own ++ [cls]).map fun c => Tm.inst (c.instPars [O])
  -- (the predicate of a binder is applied under the binder, `wrap`: `x` is two binders further out)
  let stmt : Tm := match x with
    | some x => .app (.constAt cH [O, tc]) (shift 2 0 x)
    | none => .constAt cH [O, tc]
  pure (some ⟨name, .kind n, some (.lam (.kind n) .tt (says.foldr Tm.and stmt))⟩)

/-- The binders of the types that the formulas `ms` build by a role `built:N` of the vocabulary
(`$\mathrm{N}(C)$` of a letter that the scope binds as a category, `$\mathrm{N}(X)$` of a letter that
it binds as an object of one) and that the binders `known` do not have yet (`newBuilt`). Nothing where
the article gives `N` a meaning of its own. -/
def ensureBuilts (ms : List MT) (known : List BindInfo) : M (List BindInfo) := do
  let nodes := ms.flatMap (builtNodes 32)
  if nodes.isEmpty then return []
  let mut out : List BindInfo := []
  for (nm, a) in nodes do
    let sc : Scope := ((known ++ out).map fun (b : BindInfo) => (b.name, b.ty)).reverse
    if (Elab.lookupLocal sc nm).isSome then continue
    let ta? : Option Ty := (Elab.lookupLocal sc a).map (·.2)
    match ta? with
    | some (Ty.kind _) | some (Ty.tvar _) => pure ()
    | _ => continue
    let some (_, _, obj) ← Elab.builtRole nm | continue
    if (← Elab.lookupGlob nm).isSome then continue
    match Elab.lookupLocal sc a with
    | some (_, .kind k) =>
      if !obj && (← Elab.builtIn sc nm (.tvar k) a).isNone then
        if let some bi ← newBuilt nm (.tvar k) a none then out := out ++ [bi]
    | some (j, .tvar k) =>
      if obj && (← Elab.builtIn sc nm (.tvar k) a).isNone then
        if let some bi ← newBuilt nm (.tvar k) a (some (.loc j)) then out := out ++ [bi]
    | _ => pure ()
  pure out

/-- The formulas `$\mathrm{N}(a_1,\ldots,a_m)$` in a formula, for the names `nms`, the innermost first. -/
def builtAppNodes (nms : List Codes) : Nat → MT → List MT
  | 0, _ => []
  | f + 1, m =>
    let inner := (mtChildren m).flatMap (builtAppNodes nms f)
    match m with
    | .app (.id nm) _ => if nms.contains nm then inner ++ [m] else inner
    | _ => inner

/-- A new type that the vocabulary builds from the arguments `b` by its role `built:N` (`newBuilt`, for
several types, for a type that the reading has built, and for objects of sorts of the types: the
comma category of two functors): its binder, with the class of the role at the types and the
statement of the role about the objects. None of types that do not have what the statement needs. -/
def newBuiltN (nm : Codes) (b : Elab.BuiltArgs) : M (Option BindInfo) := do
  let V := (← get).vocab
  let some tcon := V.tycon? b.con | return none
  unless b.tys.all fun t => match t with | .tvar _ => true | _ => false do return none
  let names := (← get).tyVars.map (·.1)
  let nameOf (t : Ty) : Codes := match t with | .tvar k => names.getD k [63] | _ => [63]
  let classes := (← get).tyVars.map fun (x : Codes × List Ty) => x.2
  let have_ := b.tys.flatMap (V.classesAt classes)
  -- (what the statement of the role needs of the types that it is about)
  let asks := ((V.needs b.const).filter fun c => !c.hasParAt 0).map (Ty.instPars (.par 0 :: b.tys))
  unless asks.all (V.givesClass have_) do return none
  let asks1 := if b.tys.length == 1 then tcon.argNeeds.flatMap fun c => b.tys.map fun t => Ty.tapp (.tcon c) t else []
  unless asks1.all (V.givesClass have_) do return none
  let name := Elab.builtName nm (((if b.objs.isEmpty then b.tys.map nameOf else b.objs.map (·.1)).intersperse [44]).flatten)
  let cls : Ty := .tapp (b.tys.foldl (fun f t => .tapp f t) (.tcon b.con)) (.par 0)
  let own : List Ty := tcon.needs.map fun c => Ty.tapp (.tcon c) (.par 0)
  let n ← Elab.bindType name (own ++ [cls])
  let O := Ty.tvar n
  -- (not the entries about pairs of built types, `Elab.ensureBuiltTuples`: each pair costs the kernel's
  -- audit as much as two types)
  Elab.ensureBuiltEntries b.con O b.tys
  let says : List Tm := (own ++ [cls]).map fun c => Tm.inst (c.instPars [O])
  -- (the predicate of a binder is applied under the binder, `wrap`: the objects are two binders
  -- further out)
  let stmt : Tm := b.objs.foldl (fun f o => .app f (shift 2 0 o.2)) (.constAt b.const (O :: b.tys))
  pure (some ⟨name, .kind n, some (.lam (.kind n) .tt (says.foldr Tm.and stmt))⟩)

/-- The binders of the types that the formulas `ms` build from several arguments, or from a type that
the reading has built, by a role `built:N` (`newBuiltN`), and that the binders `known` do not have
yet: each in the scope of `known` and of those before it, the innermost first
(`\mathrm{Kar}(\mathrm{Kar}(C))` after `\mathrm{Kar}(C)`). -/
def ensureBuiltsN (ms : List MT) (known : List BindInfo) : M (List BindInfo) := do
  let nms ← Elab.builtNames
  let nodes := ms.flatMap (builtAppNodes nms 32)
  if nodes.isEmpty then return []
  let mut out : List BindInfo := []
  for m in nodes do
    let .app (.id nm) _ := m | continue
    let sc : Scope := ((known ++ out).map fun (b : BindInfo) => (b.name, b.ty)).reverse
    -- (one letter of a category, or of an object of one: `ensureBuilts` has bound it)
    let st0 ← get
    let one ← Elab.builtTerm sc m
    let b? ← if one.isSome then pure none else Elab.builtArgs (Elab.term 100000) sc none m
    set st0
    let some b := b? | continue
    -- (the objects are variables of `known`, whose places are those of the scope)
    if b.objs.any fun o => (Elab.lookupLocal sc o.1).isNone then continue
    if (← Elab.builtInN sc nm b).isNone then
      if let some bi ← newBuiltN nm b then out := out ++ [bi]
  pure out

/-- Whether the letters of the formulas among the tokens contain the letters of the name `nm` in a
row (`Arr` of `$\mathrm{Arr}(C)$`): a cheap test before the formulas are parsed. -/
def lettersIn (nm : Codes) (toks : List PTok) : Bool :=
  let cs : List Nat := toks.filterMap fun (p : PTok) => match p.tok with
    | .mvar c => if p.math then some c else none
    | _ => none
  (List.range (cs.length + 1)).any fun i => nm.isPrefixOf (cs.drop i)

/-- Whether the formulas among the tokens write a product of three or more factors without
parentheses (`$X\times Y\times Z$`): two `\times` at one depth of brackets with only
letters, numerals, decorated letters and bracketed groups between them. -/
def timesChain (toks : List PTok) : Bool :=
  let fonts : List Codes := [w!"mathbb", w!"mathcal", w!"mathbf", w!"mathrm", w!"mathfrak", w!"mathscr",
    w!"overline", w!"tilde", w!"hat", w!"bar", w!"widetilde", w!"widehat", w!"prime"]
  -- (the state: whether a `\times` is pending at each open depth, the innermost first)
  let step (acc : Bool × List Bool) (p : PTok) : Bool × List Bool :=
    let (found, stack) := acc
    let setTop (b : Bool) : List Bool := match stack with | _ :: r => b :: r | [] => [b]
    if !p.math then (found, [false]) else
    match p.tok with
    | .lbrace => (found, false :: stack)
    | .rbrace => (found, match stack with | _ :: r => (if r.isEmpty then [false] else r) | [] => [false])
    | .msym c =>
      if c == 40 || c == 91 then (found, false :: stack)
      else if c == 41 || c == 93 then (found, match stack with | _ :: r => (if r.isEmpty then [false] else r) | [] => [false])
      else if c == 95 || c == 94 then (found, stack)
      else (found, setTop false)
    | .mvar _ | .mnum _ => (found, stack)
    | .cmd n =>
      if n == w!"times" then (found || stack.head?.getD false, setTop true)
      else if fonts.contains n || Math.greekNames.contains n then (found, stack)
      else (found, setTop false)
    | _ => (found, setTop false)
  (toks.foldl step (false, [false])).1

/-- The ends of the functors that a sentence names between a category of the vocabulary and another
type (`from $C$ to $D$`, one of them a `categoryName`, the other a letter or a formula that names a type
of the article as a whole, `C^{\mathrm{op}}`): the entries about two types are read at the two before
the sentence is. -/
def bindCategoryEnds : Nat → List PTok → M Unit
  | 0, _ => pure ()
  | _ + 1, [] => pure ()
  | f + 1, t :: ts => do
    let isW (p : PTok) (w : Codes) : Bool := !p.math && (match p.tok with | .word v => Grammar.lower v == w | _ => false)
    -- (the formula at the head of the tokens, and those after it)
    let formula (ts : List PTok) : Option (List PTok × List PTok) := match ts with
      | o :: r =>
        let m := r.takeWhile fun p => p.tok != .mclose
        if o.tok == .mopen && m.length < r.length then some (m, r.drop (m.length + 1)) else none
      | [] => none
    let name (m : List PTok) : Codes := match m with
      | [p] => (match p.tok with | .mvar c => [c] | .cmd n => 92 :: n | _ => [])
      | _ => []
    let type (m : List PTok) : M (Option Ty) := do
      let sc : Scope := ((← get).envBinders.map fun (b : BindInfo) => (b.name, b.ty)).reverse
      if let some t ← Elab.categorySort [] (name m) then return some t
      let some e := (Math.simplify (m.length + 1) m).bind Math.parseFormula | return none
      Elab.wholeTypeOf (Elab.term 100000) sc none e
    if isW t w!"from" then
      if let some (x, to :: r) := formula ts then
        if let some (y, _) := formula r then
          if isW to w!"to" && [x, y].any (fun m => (Elab.categoryOfName (name m)).isSome) then
            tryCatch (do
              let (some a, some b) := (← type x, ← type y) | return
              Elab.ensureMaps (.fn a b)) fun e => if e.code == E.finding then throw e else pure ()
    bindCategoryEnds f ts

/-- The products that a sentence of a result or a proof writes (`$X\times Y$` in a
signature, a binder or a formula), of types that the result has bound: bound in the result
before the sentence is read, for the rest of the result. -/
def bindProductsCore (inText : Bool) (toks : List PTok) : M Unit := do
  modify fun st => { st with timesChained := timesChain toks }
  if inText then return
  -- (and the opposites of categories of the result, `$C^{\mathrm{op}}$`: before the products, of
  -- which they may be factors)
  if (← Elab.oppositeConsts).isSome && toks.any (fun (p : PTok) => p.tok == .cmd w!"mathrm" || p.tok == .cmd w!"operatorname" || p.tok == .cmd w!"text") then
    let fs := Notation.formulas (toks.length + 1) toks []
    let ms : List MT := fs.filterMap fun (f : List PTok) =>
      (Math.simplify (f.length + 1) f).bind fun ts =>
        (Math.parseFormula ts) <|> (Math.parseSig ts) <|> ((Grammar.binderIn ts).map (·.2))
    let new ← ensureOpposites ms (← get).envBinders
    if !new.isEmpty then modify fun st => { st with envBinders := st.envBinders ++ new }
  -- (the tensor products of modules of the result, `$M\otimes_R N$`, and those of the pure tensors
  -- `$m\otimes n$` of its elements: before the products, of which they may be factors)
  if toks.any (fun (p : PTok) => p.tok == .cmd w!"otimes") && (← Elab.tensorConsts).isSome then
    let fs := Notation.formulas (toks.length + 1) toks []
    let ms : List MT := fs.filterMap fun (f : List PTok) =>
      (Math.simplify (f.length + 1) f).bind fun ts =>
        (Math.parseFormula ts) <|> (Math.parseSig ts) <|> ((Grammar.binderIn ts).map (·.2))
    let new ← ensureTensors ms (← get).envBinders
    if !new.isEmpty then modify fun st => { st with envBinders := st.envBinders ++ new }
  -- (the disjoint unions of families of subsets of the result, `$\bigsqcup_{i\in I}A_i$`)
  if toks.any (fun (p : PTok) => p.tok == .cmd w!"bigsqcup") && (← Elab.sigmaConsts).isSome then
    let fs := Notation.formulas (toks.length + 1) toks []
    let ms : List MT := fs.filterMap fun (f : List PTok) =>
      (Math.simplify (f.length + 1) f).bind fun ts =>
        (Math.parseFormula ts) <|> (Math.parseSig ts) <|> ((Grammar.binderIn ts).map (·.2))
    let new ← ensureSigmas ms (← get).envBinders
    if !new.isEmpty then modify fun st => { st with envBinders := st.envBinders ++ new }
  -- (and the categories of functors between categories of the result, `$\mathrm{Fun}(D,E)$`:
  -- after the opposites, of which they may be made)
  if (← Elab.functorCatClass).isSome && toks.any (fun (p : PTok) => p.tok == .cmd w!"mathrm" || p.tok == .cmd w!"operatorname") then
    let fs := Notation.formulas (toks.length + 1) toks []
    let ms : List MT := fs.filterMap fun (f : List PTok) =>
      (Math.simplify (f.length + 1) f).bind fun ts =>
        (Math.parseFormula ts) <|> (Math.parseSig ts) <|> ((Grammar.binderIn ts).map (·.2))
    let new ← ensureFunctorCats ms (← get).envBinders
    if !new.isEmpty then modify fun st => { st with envBinders := st.envBinders ++ new }
  -- (and the slice and coslice categories of categories of the result, `$C/X$`, `$X/C$`)
  if toks.any (fun (p : PTok) => p.math && p.tok == .msym 47) && ((← Elab.sliceRole false).isSome || (← Elab.sliceRole true).isSome) then
    let fs := Notation.formulas (toks.length + 1) toks []
    let ms : List MT := fs.filterMap fun (f : List PTok) =>
      (Math.simplify (f.length + 1) f).bind fun ts =>
        (Math.parseFormula ts) <|> (Math.parseSig ts) <|> ((Grammar.binderIn ts).map (·.2))
    let new ← ensureSlices ms (← get).envBinders
    if !new.isEmpty then modify fun st => { st with envBinders := st.envBinders ++ new }
  -- (and the types that the vocabulary builds from a category or an object of the result,
  -- `$\mathrm{Arr}(C)$`, `$\mathrm{Sub}(X)$`: `ensureBuilts`)
  let bns ← Elab.builtNames
  if bns.any (fun nm => lettersIn nm toks) then
    let fs := Notation.formulas (toks.length + 1) toks []
    let ms : List MT := fs.filterMap fun (f : List PTok) =>
      (Math.simplify (f.length + 1) f).bind fun ts =>
        (Math.parseFormula ts) <|> (Math.parseSig ts) <|> ((Grammar.binderIn ts).map (·.2))
    let new ← ensureBuilts ms (← get).envBinders
    if !new.isEmpty then modify fun st => { st with envBinders := st.envBinders ++ new }
    let new ← ensureBuiltsN ms (← get).envBinders
    if !new.isEmpty then modify fun st => { st with envBinders := st.envBinders ++ new }
  if !(toks.any fun (p : PTok) => p.tok == .cmd w!"times") then return
  let fs := Notation.formulas (toks.length + 1) toks []
  -- (also the domain of a list of variables, `$p,q\in X\times Y$`)
  let ms : List MT := fs.filterMap fun (f : List PTok) =>
    (Math.simplify (f.length + 1) f).bind fun ts =>
      (Math.parseFormula ts) <|> (Math.parseSig ts) <|> ((Grammar.binderIn ts).map (·.2))
  let new ← ensureProducts ms (← get).envBinders
  if !new.isEmpty then modify fun st => { st with envBinders := st.envBinders ++ new }

/-- `bindProductsCore`, and the functors from or to a category of the vocabulary that the sentence
names (`bindCategoryEnds`): after the types that the sentence builds, of which one may be the other
end. -/
def bindProducts (inText : Bool) (toks : List PTok) : M Unit := do
  bindProductsCore inText toks
  if !inText && toks.any fun (p : PTok) => match p.tok with | .cmd (64 :: 67 :: _) => true | _ => false then
    bindCategoryEnds (toks.length + 1) toks

/-- The sets that the predicate of a set variable says the variable is a subset of (`a
subset $C$ of $A$`, `$C\subseteq A$`), each as the number of binders from the variable back
to that set (`1`: the binder just before it). The predicate is a term of the scope with the
variable pushed. -/
def subsetsOf (p : Tm) : List Nat :=
  let rec parts : Nat → Tm → List Nat
    | 0, _ => []
    | f + 1, t =>
      match Notation.headBeta 8 t with
      | .and a b => parts f a ++ parts f b
      | .all _ (.imp (.app (.loc 1) (.loc 0)) (.app (.loc (k + 3)) (.loc 0))) => [k + 1]
      | _ => []
  match p with
  | .lam _ .tt body => parts 8 body
  | _ => []

def binderInfosRaw (b : Bind) (before : List BindInfo := []) : M (List BindInfo) :=
  let outer : Scope := (before.map fun b => (b.name, b.ty)).reverse
  match b with
  -- (a multi-index `I\in\mathbb{N}_0^n`: its components `I_1`, …, `I_n`)
  | .every vs d => everyIn outer vs d before
  | .noun np => nounBindersImplicit np outer
  | .hyp b => binderInfosRaw b before
  | .on _ => pure []
  | .ifCond φ => do
    -- the free variables of φ range over ℝ; φ is the domain of the last one. The
    -- variables bound before (of the result: `Let $n\ge1$. If $x\in[0,n]$, …`) are not
    -- bound again
    let st ← get
    let free := ((dropBoundIndices st φ (freeIds 64 [] φ)).filter fun n => !(st.globs.zipIdx.any fun (g, i) => g.key == n && !g.family && Elab.visibleIn st i) && !constName n && !st.vocab.symbols.any (·.sym == n) && !st.vocab.methods.any (·.op == .fn n)).eraseDups
    -- (a symbol of an earlier sentence that Leanify did not read is an object of the
    -- article, not a variable: `If $q>2-s$` about the `q` and `s` introduced in words)
    -- (not a variable that the result or the sentence has bound: `Let $T$ be …. If
    -- $K\subseteq\{…T(x)…\}$, …`)
    let unreadHere (n : Codes) : Bool := st.unreadIds.contains n ||
      st.unreadLocal.any fun (e, m) => m == n && (e == st.curEnv || st.curProved == some e)
    if let some v := free.find? (fun n => unreadHere n && !before.any (·.name == n)) then
      fail E.undefined v
    -- (`U_1` of a sequence `U` bound before is its term, not a variable)
    let free := free.filter fun n => (termOfSeq before n).isNone
    let free := (seqFree st [] φ free).filter fun n => !before.any (·.name == n)
    -- (a term `x_1` of a sequence is not a variable of its own)
    if let some x := free.find? fun n => st.seqs.any (·.1 == n) then
      fail E.finding (w!"a condition on the terms of the sequence " ++ x ++ w!" together with new variables: state it where " ++ x ++ w!" is introduced (with $…$)")
    -- (`If $a,b\in R$ and $ab=0$` for a structure `R`: the variables are its elements)
    let rec memsOf : Nat → MT → List (Codes × MT)
      | 0, _ => []
      | f + 1, m => match m with
        | .conj xs => xs.flatMap (memsOf f)
        | .land x y => memsOf f x ++ memsOf f y
        | .chain (.id v) [(.mem, d)] => [(v, d)]
        | .chain (.tuple xs) [(.mem, d)] => xs.filterMap fun x => match x with | .id v => some (v, d) | _ => none
        | _ => []
    let mems := memsOf 8 φ
    -- (`Let $X\sim N(\mu,\sigma^2)$`: `X` is a random variable)
    let rvTy : Option Ty := ((← get).vocab.methods.find? (·.op == .fn w!"@at")).map (·.ty)
    let rec simsOf : Nat → MT → List Codes
      | 0, _ => []
      | f + 1, m => match m with
        | .conj xs => xs.flatMap (simsOf f)
        | .land x y => simsOf f x ++ simsOf f y
        | .chain (.id v) [(.sim, _)] => [v]
        | _ => []
    let sims := simsOf 8 φ
    let tyOf (v : Codes) : M Ty := do
      if sims.contains v then
        if let some t := rvTy then return t
      match mems.find? (·.1 == v) with
      | some (_, d) =>
        let st0 ← get
        let t ← tryCatch (do let (t, _) ← domainOf false d outer; pure t) fun _ => do set st0; pure Ty.real
        pure (if Elab.isBase t then t else .real)
      | none => pure .real
    let tys ← free.mapM tyOf
    match free.reverse with
    | [] => fail E.unsupported
    | last :: _ =>
      let sc : Scope := (free.zip tys).reverse ++ outer
      let (p, pty) ← Elab.term 100000 sc none φ
      if pty != .prop then fail E.type
      let lty := (tys.getLast?).getD .real
      -- the predicate is applied to the last variable where all of them are bound,
      -- so `φ` is shifted past its own (unused) argument
      pure ((free.zip tys).map fun (v, t) => (⟨v, t, if v == last then some (.lam lty .tt (shift 1 0 p)) else none⟩ : BindInfo))
  | .many bs => do
    let mut out : List BindInfo := []
    for b in bs do
      match b with
      | .every vs d =>
        -- (a product of types bound before it, `$p,q\in X\times Y$ with …`: bound before
        -- the variables; and an opposite, `$X\in C^{\mathrm{op}}$`)
        out := out ++ (← ensureOpposites [d] (before ++ out))
        out := out ++ (← ensureTensors [d] (before ++ out))
        out := out ++ (← ensureSigmas [d] (before ++ out))
        out := out ++ (← ensureFunctorCats [d] (before ++ out))
        out := out ++ (← ensureSlices [d] (before ++ out))
        out := out ++ (← ensureBuilts [d] (before ++ out))
        out := out ++ (← ensureBuiltsN [d] (before ++ out))
        out := out ++ (← ensureProducts [d] (before ++ out))
        out := out ++ (← everyAfter (before ++ out) vs d)
      -- `For every $x\in A$ with $φ$`: a condition on the variables bound before it,
      -- part of the domain of the last one
      | .ifCond φ => out ← attachCond before out φ
      -- `For every positive integer $n$ and every $x\in[0,1]$`: a noun phrase, whose
      -- condition may use the variables bound before it
      | .noun np => do
        out := out ++ (← nounBindersImplicit np ((before ++ out).map fun b => (b.name, b.ty)).reverse)
      | _ => fail E.unsupported
    pure out
where
  /-- `Let $x\in(0,1]$ and $e\in[0,x]$`: a domain may use the variables bound
  before it; its predicate is applied where they and the variable are bound. -/
  everyAfter (before : List BindInfo) (vs : List Codes) (d : MT) : M (List BindInfo) :=
    everyIn (before.map fun b => (b.name, b.ty)).reverse vs d before
  /-- The same, with the domain in the scope `sc` of the binders around it (`known`: these
  binders, where the caller has them: `sc` is their scope). -/
  everyIn (sc : Scope) (vs : List Codes) (d : MT) (known : List BindInfo := []) : M (List BindInfo) := do
    -- `(x,y)\in K` (`@tuplein K`): the components of a pair in a set of pairs, a set of the
    -- scope or of the article; each has the type of its place, and the last one carries the
    -- condition that the pair is in `K`
    if let .app (.id tup) [d'] := d then
      if tup == w!"@tuplein" then
        let (dt, dty) ← Elab.term 100000 sc none d'
        let n := vs.length
        -- (a set of elements of the product of two types, `$(x,y)\in X\times Y$`, `$(x,y)\in
        -- S$`: the two components, the second with the condition that the pair is in the set)
        if let (.fn (.tvar k) .prop, 2) := (dty, n) then
          if let (some (ta, tb), some (_, _, cM, _)) := (← Elab.pairsOf k, ← Elab.pairConsts) then
            -- (`$(a,b)\in A\times B$`: `a` in `A` and `b` in `B`)
            if let (.app (.id op) [da, db], [v1, v2]) := (d', vs) then
              if op == w!"\\times" then
                let (ta', pa) ← domainOf false da sc
                let (tb', pb) ← domainOf false db sc
                if ta' == ta && tb' == tb then
                  return [(⟨v1, ta, pa.map (shift 1 0)⟩ : BindInfo), (⟨v2, tb, pb.map (shift 2 0)⟩ : BindInfo)]
            let whole : Bool := match dt with | .lam _ .tt .tt => true | _ => false
            let pair : Tm := .app (.app (.constAt cM [.tvar k, ta, tb]) (.loc 2)) (.loc 0)
            let p : Option Tm := if whole then none else some (.lam tb .tt (.app (shift 3 0 dt) pair))
            return (vs.zip [ta, tb]).zipIdx.map fun ((v, ty), i) => (⟨v, ty, if i == 1 then p else none⟩ : BindInfo)
        let (tys, res) := (List.range n).foldl (fun (acc : List Ty × Ty) _ => match acc.2 with
          | .fn a b => (acc.1 ++ [a], b)
          | r => (acc.1, r)) (([] : List Ty), dty)
        if tys.length != n || res != .prop then
          fail E.finding (w!"$(" ++ (vs.intersperse [44]).flatten ++ w!")\\in…$: the set is not a set of such tuples")
        let args := (List.range n).map fun i => if i + 1 == n then Tm.loc 0 else Tm.loc (n - i)
        let p := Tm.lam (tys.getLastD .real) .tt (args.foldl Tm.app (shift (n + 1) 0 dt))
        return (vs.zip tys).zipIdx.map fun ((v, ty), i) => (⟨v, ty, if i + 1 == n then some p else none⟩ : BindInfo)
    -- `$a\in A$` for a set that the result has bound a domain of (`Notation.domainName`): an
    -- element of the domain
    if let .id a := d then
      let name := 92 :: Notation.domainName a
      let env : List BindInfo := (← get).envBinders
      let found : Option Nat := (sc.findSome? fun ((n, t) : Local) => match t with
          | .kind k => if n == name then some k else none
          | _ => none).orElse fun _ => env.findSome? fun (b : BindInfo) => match b.ty with
          | .kind k => if b.name == name then some k else none
          | _ => none
      if let some k := found then
        return vs.map fun v => (⟨v, .tvar k, none⟩ : BindInfo)
      -- `$c\in C$` for a subset `C` of a set that the result has bound a domain of (`Let $C$
      -- be a subset of $A$.`): an element of the domain that is in `C`. The binder of `C`
      -- says that it is such a subset. (The binders up to `C`, and the place of `C` in the
      -- scope: from the caller's binders, or from those of the result where the scope ends
      -- with them)
      let upTo : Option (List BindInfo × Nat) :=
        match (known.zipIdx.filter fun ((b, _) : BindInfo × Nat) => b.name == a).getLast? with
        | some (_, i) => some (known.take (i + 1), known.length - 1 - i)
        | none =>
          if !known.isEmpty then none else
          match Elab.lookupLocal sc a, (env.zipIdx.filter fun ((b, _) : BindInfo × Nat) => b.name == a).getLast? with
          | some (j, _), some (_, i) =>
            let kn := env.take (i + 1)
            if (sc.drop j).take (i + 1) == (kn.map fun (b : BindInfo) => (b.name, b.ty)).reverse then some (kn, j) else none
          | _, _ => none
      if let some (kn, j) := upTo then
        if let some cb := kn.getLast? then
          if let (.fn el .prop, some p) := (cb.ty, cb.pred) then
            for dist in subsetsOf p do
              if dist + 1 ≤ kn.length then
                if let some ab := kn[kn.length - 1 - dist]? then
                  let dname := 92 :: Notation.domainName ab.name
                  let dk : Option Nat := (sc.findSome? fun ((n, t) : Local) => match t with
                      | .kind k => if n == dname then some k else none
                      | _ => none).orElse fun _ => env.findSome? fun (b : BindInfo) => match b.ty with
                      | .kind k => if b.name == dname then some k else none
                      | _ => none
                  if let some k := dk then
                    if let some (ci, s) ← Elab.domainOf k then
                      if s == el && ab.ty == .fn el .prop then
                        -- (`C` in the scope `sc`, under the variable of the predicate)
                        let q : Tm := .lam (.tvar k) .tt (.app (.loc (j + 1)) (.app (.constAt ci [.tvar k, el]) (.loc 0)))
                        return (vs.zipIdx.map fun ((v, n) : Codes × Nat) => (⟨v, .tvar k, some (shift (n + 1) 0 q)⟩ : BindInfo))
    -- a multi-index: its components
    let (vs, d) := match vs, multiIndex d with
      | [v], some (base, n) => ((List.range n).map fun k => v ++ [95] ++ (Nat.toDigits 10 (k + 1)).map Char.toNat, base)
      | _, _ => (vs, d)
    -- (`x_1,\ldots,x_n\in\mathbb{R}` with a letter `n` that nothing defines, `Let $a<b$.`
    -- with `b`: a number bound with the variables, before them)
    let st0 ← get
    let (ty, p, pre) ← tryCatch (do let (t, q) ← binderDomain vs d sc; pure (t, q, ([] : List BindInfo))) fun e => do
      -- (also an end of an interval, `Let $a<b$.`: `b` a number bound before `a`)
      let some h := (match d with
          | .app (.id s) [_, .id h, _] => if s == w!"@seq" then some h else none
          -- (`u\in\mathbb{R}^n` with the field `vectors`: the dimension, a number bound before)
          | .sup (.id r) (.id h) => if (w!"\\mathbb{R}").isPrefixOf r then some h else none
          -- (`Q\in\mathbb{R}^{m\times n}` with the field `matrices`: its numbers of rows and columns)
          | .sup (.id r) (.app (.id tm) [.id a, .id b]) =>
            if r == w!"\\mathbb{R}" && tm == w!"\\times" then (if b == e.detail then some b else some a) else none
          | .ival lo hi _ _ => match lo, hi with
            | .id h, _ => if h == e.detail then some h else (match hi with | .id h' => some h' | _ => none)
            | _, .id h => some h
            | _, _ => none
          | _ => none) | throw e
      if !(e.code == E.undefined || e.code == E.free) || e.detail != h || sc.any (·.1 == h) then throw e
      set st0
      -- (the other of the two letters of `m\times n`, where nothing defines it either)
      let other : Option Codes := match d with
        | .sup _ (.app _ [.id a, .id b]) => if a == b then none else some (if h == a then b else a)
        | _ => none
      tryCatch (do
          let (t, q) ← binderDomain vs d ((h, .real) :: sc)
          pure (t, q, [(⟨h, .real, none⟩ : BindInfo)])) fun e2 => do
        let some h2 := other | throw e2
        if !(e2.code == E.undefined || e2.code == E.free) || e2.detail != h2 || sc.any (·.1 == h2) then throw e2
        set st0
        -- (in the order in which they are written)
        let (o, i) := match d with
          | .sup _ (.app _ [.id a, _]) => if a == h then (h, h2) else (h2, h)
          | _ => (h, h2)
        let (t, q) ← binderDomain vs d ((i, .real) :: (o, .real) :: sc)
        pure (t, q, [(⟨o, .real, none⟩ : BindInfo), (⟨i, .real, none⟩ : BindInfo)])
    let (bis, _) := vs.foldl (fun (acc, j) v =>
      (acc ++ [(⟨v, ty, p.map (shift (j + 1) 0)⟩ : BindInfo)], j + 1)) (([] : List BindInfo), 0)
    pure (pre ++ bis)

/-- The binders among `bs` whose variables are `used`, in their order. A used binder
whose domain uses the binders before it (`e\in[0,x]`) keeps them all. -/
def binderInfos (b : Bind) (before : List BindInfo := []) : M (List BindInfo) := do
  declaredInts (← binderInfosRaw b before)

/-- The binders of `env` without those named in `names` (rebound by a new binder) and
without the binders whose domains use one of them (`For every cyclic group $X$ and every
subgroup $Y$ of $X$, …` before `Let $X$ be a group`: `Y` was about the old `X`); the domains
of the others no longer count the removed binders. -/
def dropShadowed (env : List BindInfo) (names : List Codes) : List BindInfo := Id.run do
  let mut removed : List Nat := []
  let mut out : List BindInfo := []
  for (b, j) in env.zipIdx do
    -- (a binder is about an earlier one whose variable its condition names, or whose type,
    -- bound by that binder, is in its type: `$g\in G$` is about the group `G`)
    let mentions (i : Nat) : Bool :=
      (b.pred.any fun p => Tm.subst (.num 0) (j - i) p != Tm.subst (.num 1) (j - i) p) ||
      (match env[i]? with
        | some ⟨_, .kind k, _⟩ => i != j && (b.ty.tvars.contains k || b.pred.any (Tm.anyTy fun t => t.tvars.contains k))
        | _ => false)
    if names.contains b.name || removed.any mentions then
      removed := removed ++ [j]
    else
      -- (lower the indices past the removed binders, the farthest first: a nearer one keeps
      -- its index)
      let p := removed.foldl (fun (acc : Option Tm) i => acc.map (Tm.subst (.num 0) (j - i))) b.pred
      out := out ++ [{ b with pred := p }]
  return out

/-- The types that the article binds among the types inside a term. -/
def tvarsIn (t : Tm) : List Nat :=
  let rec go : Tm → List Nat
    | .constAt _ tys => tys.flatMap Ty.tvars
    | .globAt _ σ => σ.flatMap fun e => e.2.tvars
    | .inst c | .numAt _ c => c.tvars
    | .app g x => go g ++ go x
    | .lam t d b => t.tvars ++ go d ++ go b
    | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
    | .and x y | .or x y | .imp x y | .iff x y | .guard x y => go x ++ go y
    | .neg x | .abs x | .powNat x _ | .not x => go x
    | .cases c v r => go c ++ go v ++ go r
    | .undef t => t.tvars
    | .all t b | .ex t b | .the t b => t.tvars ++ go b
    | _ => []
  (go t).eraseDups

/-- The Lean classes of a type that has an element for a reason other than its numerals (`1`
of a group): `tests/BoundObjects/Statements.lean` proves it of each. -/
def classesWithElement : List Codes :=
  [w!"Nonempty", w!"Nontrivial", w!"Infinite", w!"ConnectedSpace", w!"OrderBot", w!"OrderTop", w!"CompleteLattice",
    w!"CategoryTheory.MonoidalCategory", w!"CategoryTheory.Limits.HasZeroObject",
    w!"CategoryTheory.Limits.HasInitial", w!"CategoryTheory.Limits.HasTerminal",
    w!"CategoryTheory.IsFiltered", w!"CategoryTheory.IsCofiltered"]

/-- Whether a type is known to have an element: the real numbers, a type of the vocabulary, a
type that the article binds with a structure or a property that gives it one (a group has `1`,
an abelian category a zero object, a nonempty set), and the maps into such a type. Of a set, a
space, a category or a sort of the vocabulary the reading does not know it. -/
def hasElement (st : St) : Ty → Bool
  | .real | .prop | .base _ | .kind _ => true
  | .fn _ b => hasElement st b
  | .tvar k => (((st.tyVars[k]?).map (·.2)).getD [] ++ (st.tyProps.lookup k).getD []).any fun c =>
    match c.conApp with
    | some (i, _) => (st.vocab.classesFrom i).any fun j => (st.vocab.tycon? j).any fun t =>
        !t.numerals.isEmpty || classesWithElement.contains t.lean
    | none => false
  | _ => false

/-- The binders of `bs` that a claim needs which uses the variables `used0`: these, the types
and the variables that they are about, and the binders that say something about the types and
variables that are used. `inh`: whether a type has an element (`hasElement`). `opening`: the
binders that a claim opened. `standing`: the binders are those of the running text, of which a
result has the ones that it uses, or the parameters of a definition: no others then. -/
def usedBinders (bs : List BindInfo) (used0 : List Codes) (inh : Ty → Bool) (opening : List BindInfo := [])
    (opened : List BindInfo := opening) (standing : Bool := false) : List BindInfo :=
  -- (a binder whose condition is about a used variable is used too: `Let $K$ be a field
  -- with $\operatorname{char}(K)=p>0$` says what `p` is; not the binder that a claim opened,
  -- `For every $y\ge0$ with $h(y)=1$, …`, which a later sentence has only where it names `y`)
  let mentions (j i : Nat) : Bool := match bs[j]? with
    -- (what a type that the vocabulary builds from objects, `$\mathrm{Comma}(F,G)$`, is built from says
    -- nothing about them: there always is such a type, and a claim has it where it names it)
    | some b => !opening.contains b && !((match b.ty with | .kind _ => true | _ => false) && (w!"\\@B").isPrefixOf b.name) &&
      b.pred.any fun p => Tm.subst (.num 0) (j - i) p != Tm.subst (.num 1) (j - i) p
    | none => false
  let step (u : List Codes) : List Codes :=
    u ++ ((bs.zipIdx.filter fun (b, j) => !u.contains b.name &&
      (bs.zipIdx.any fun (b', i) => i < j && u.contains b'.name && mentions j i)).map (·.1.name))
  -- (the types that the used binders are about are used: `$g\in G$` keeps the group `G`)
  let typesOnce (u : List Codes) : List Codes :=
    let ks := (bs.filter fun b => u.contains b.name).flatMap fun b =>
      b.ty.tvars ++ (match b.pred with | some p => if p.anyTy (fun _ => true) then tvarsIn p else [] | none => [])
    u ++ ((bs.filter fun b => !u.contains b.name && (match b.ty with | .kind k => ks.contains k | _ => false)).map (·.name))
  -- (a type built from types keeps them: the product `$X\times Y$` its factors, a domain
  -- the type of its objects, a quotient the type it is a quotient of, to any depth)
  let typesOf (u : List Codes) : List Codes := bs.foldl (fun u _ => typesOnce u) (typesOnce u)
  let conditioned (b : BindInfo) : Bool := match b.pred with
    | some (.lam _ .tt .tt) | none => false
    | some _ => true
  -- (a binder with a condition, of objects built from types that are all used, is a
  -- hypothesis about these types: `let $\varphi\colon G\to H$ be an isomorphism` for a claim
  -- about `G` and `H`, `let $g\in G$ with $g\ne1$` for a claim about `G`)
  let aboutTypes (u : List Codes) : List Codes :=
    let kinds : List Nat := bs.filterMap fun b => match b.ty with
      | .kind k => if u.contains b.name then some k else none
      | _ => none
    u ++ ((bs.filter fun b => !u.contains b.name && (match b.ty with | .kind _ => false | _ => true) &&
      conditioned b && !b.ty.tvars.isEmpty && b.ty.tvars.all kinds.contains).map (·.name))
  -- (the map of a type that `$G/N$` binds says what the type is: used where the type is)
  let builtMaps (u : List Codes) : List Codes :=
    let kinds : List Nat := bs.filterMap fun b => match b.ty with
      | .kind k => if u.contains b.name then some k else none
      | _ => none
    u ++ ((bs.filter fun b => !u.contains b.name && Notation.isQuotMap b.name && (match b.ty with
      | .fn _ (.tvar k) => kinds.contains k
      | _ => false)).map (·.name))
  -- (a binder that is about a used type and that may have no value is used too: `let $E$ be a
  -- fibre functor over $C$` for a claim about `C`, `let $F$ be a quiver covering on $V$ with
  -- values in $W$` for a claim about `V`, `let $x\in X$` of a set `X`. Without it the claim would
  -- be said of every `C`. A type that the reading binds itself, for a product or an opposite
  -- category, exists)
  let mayFail (b : BindInfo) : Bool := conditioned b || !inh b.ty
  let connected (u : List Codes) : List Codes :=
    let kinds : List Nat := bs.filterMap fun b => match b.ty with
      | .kind k => if u.contains b.name then some k else none
      | _ => none
    if kinds.isEmpty then u else
    u ++ ((bs.filter fun b => !u.contains b.name && b.name.take 2 != [92, 64] && !opened.contains b &&
      match b.ty with
      | .kind k => b.pred.any fun p => (tvarsIn p).any fun j => j != k && kinds.contains j
      | t => mayFail b && (t.tvars ++ (b.pred.map tvarsIn).getD []).any kinds.contains).map (·.name))
  let rec grow : Nat → List Codes → List Codes
    | 0, u => u
    | f + 1, u =>
      let u' := typesOf (step (connected u))
      if u'.length == u.length then u else grow f u'
  let used := typesOf (step (step (step used0)))
  let used := typesOf (step (step (aboutTypes used)))
  let used := if standing then used else grow bs.length used
  let used := typesOf (builtMaps used)
  let dependent (b : BindInfo) : Bool := b.pred.any fun p => shift 1 0 p != p
  let lastDep := ((bs.zipIdx.filter fun (b, _) => used.contains b.name && dependent b).map (·.2)).getLast?
  (bs.zipIdx.filter fun (b, i) => used.contains b.name || lastDep.any (i ≤ ·)).map (·.1)

/-- The variables of a list of binders, each domain in the scope of the variables
before it (`For $x\in(0,1]$ and $e\in[0,x]$`). -/
def bindersInfos (binds : List Bind) (before : List BindInfo := []) : M (List BindInfo) := do
  let mut out : List BindInfo := []
  let st ← get
  -- (a binder or a condition after others of the same sentence, about variables that they
  -- already bind, is a condition on them: `Let $a$ and $b$ be real numbers with $a\ge0$,
  -- $b\ge0$ and $|b|<1$` does not bind `b` again)
  let restates (out : List BindInfo) (φ : MT) : Bool :=
    let fr := ((dropBoundIndices st φ (freeIds 64 [] φ)).filter fun n =>
      !(st.globs.zipIdx.any fun (g, i) => g.key == n && !g.family && Elab.visibleIn st i) && !constName n && !st.vocab.symbols.any (·.sym == n) && !st.vocab.methods.any (·.op == .fn n)).eraseDups
    -- (it may also use the variables bound before: `Let $c>0$. Let $v$ be a real number
    -- with … and $|v|<c$.`)
    fr.any (fun n => out.any (·.name == n)) && fr.all fun n => out.any (·.name == n) || before.any (·.name == n)
  let objNouns := (← get).objNouns
  for b in binds do
    -- (a noun of the article with the complement of its definition, `Let $R$ be a lift.`: the
    -- complement may name a product, which is bound before the binder)
    let b := match b with
      | .noun np => Bind.noun (objNounComplement objNouns np)
      | b => b
    -- (a product of types that the binders before have bound, `Let $X$ and $Y$ be sets and
    -- let $f\colon X\times Y\to Z$ be a map.`: the product is bound before the binder)
    let maths : List MT := match b with
      | .every _ d => [d]
      | .noun np => (mathsOf np).filterMap fun ts => (Math.parseFormula ts) <|> (Math.parseSig ts)
      | _ => []
    -- (and the opposite of a category that they have bound, `let $F\colon C^{\mathrm{op}}\to D$ be
    -- a functor`: bound before the binder, and before a product of which it is a factor)
    out := out ++ (← ensureOpposites maths (before ++ out))
    out := out ++ (← ensureTensors maths (before ++ out))
    out := out ++ (← ensureSigmas maths (before ++ out))
    -- (and a category of functors, `let $F\colon C\to\mathrm{Fun}(D,E)$ be a functor`)
    out := out ++ (← ensureFunctorCats maths (before ++ out))
    out := out ++ (← ensureSlices maths (before ++ out))
    out := out ++ (← ensureBuilts maths (before ++ out))
    out := out ++ (← ensureBuiltsN maths (before ++ out))
    out := out ++ (← ensureProducts maths (before ++ out))
    match b with
    | .every vs d =>
      if !vs.isEmpty && vs.all (fun n => out.any (·.name == n)) then
        -- (`(x,y)\in K` of a pair of variables bound before: the pair is in `K`)
        let cs := match d with
          | .app (.id tup) [d'] =>
            if tup == w!"@tuplein" then [MT.chain (.tuple (vs.map MT.id)) [(.mem, d')]] else vs.map fun v => condOfDomain v d
          | _ => vs.map fun v => condOfDomain v d
        out ← attachCond before out (match cs with | [c] => c | _ => .conj cs)
      else out := out ++ (← binderInfosRaw.everyAfter (before ++ out) vs d)
    | .noun np => out := out ++ (← nounBindersImplicit np ((before ++ out).map fun b => (b.name, b.ty)).reverse)
    | .ifCond φ => if restates out φ then out ← attachCond before out φ else out := out ++ (← binderInfosRaw b (before ++ out))
    | b => out := out ++ (← binderInfosRaw b (before ++ out))
  declaredInts out

def scopeOf (bs : List BindInfo) : Scope := (bs.map fun b => (b.name, b.ty)).reverse

def wrap (bs : List BindInfo) (body : Tm) : Tm :=
  forallBinders (bs.map fun b => (b.name, b.ty, b.pred.map fun p => Tm.app p (.loc 0))) body

/-- The implicit parameters of the definitions named among `ids` (visible here). A
definition whose name has a letter as subscript (`\delta_n`, defined among the variables
of a result) is not among the free identifiers of a formula, where `n` alone is one: the
callers name it by `subKeys`. -/
def implicitVars (st : St) (ids : List Codes) : List Codes :=
  ids.flatMap fun n =>
    let rec find : Nat → List Glob → Option Nat
      | _, [] => none
      | i, g :: gs => match find (i + 1) gs with
        | some j => some j
        | none => if g.key == n && Elab.visibleIn st i then some i else none
    match find 0 st.globs with
    | some i => (st.implicits.lookup i).getD []
    | none => []

/-- The variables that the notions of the article named in the sentence were defined with
(`St.implicits`): a sentence with the word `good` after `Let $H$ be a subgroup of $G$. An
element $g\in G$ is called good if …` uses `H`. -/
def notionVars (st : St) : List Codes :=
  st.notions.flatMap fun (name, i) =>
    match st.implicits.lookup i with
    | some ns => if name.all (fun w => w == w!"-" || st.sentWords.contains (Grammar.lower w)) then ns else []
    | none => []

mutual
def clauseMaths : Clause → List MT
  | .fact f | .holds f => [f]
  | .deriv d _ c => [d, c]
  | .scoped f _ _ e => f :: e.toList
  | .everyNP np b _ => b :: (mathsOf np).filterMap Math.parseFormula
  | .everyIs np _ _ => (mathsOf np).filterMap Math.parseFormula
  | .everyMod np md => ((mathsOf np) ++ (mathsOf md)).filterMap Math.parseFormula
  | .exists_ m => [m]
  | .extremumOf _ v f _ a _ => v :: f.toList ++ a.toList
  | .increasing ms => ms
  | .monoFns fs d _ => d :: fs.map fun f => match f with
    | .app g args => .app g (args.filter fun a => match a with | .id n => n != w!"\\cdot" | _ => true)
    | _ => f
  | .forCond f c => [f, c]
  | .ranges _ b => [b]
  | .extremaOver items f _ _ cond => items.map (·.2) ++ [f, cond]
  | .increases f a b => [f, a, b]
  | .sends m f g => [m, f, g]
  | .every _ d b => [d, b]
  | .equalityOn s => [s]
  | .equalityWhen φ => [φ]
  | .ifThen c cl => c :: clauseMaths cl
  | .ifClause h cl => clauseMaths h ++ clauseMaths cl
  | .adjectives s adjs => (match s with
    | .app g args => .app g (args.filter fun a => match a with | .id n => n != w!"\\cdot" | _ => true)
    | _ => s) :: adjs.filterMap (·.2)
  | .notions s _ _ => [s]
  | .isA s np _ => s :: (mathsOf np).filterMap Math.parseFormula
  -- (with the set of a binder written as a formula, `there is no $x\in A$ with …`: `A` may be
  -- a set that the result binds)
  | .thereIs b c => (match b with | .every _ d => [d] | _ => []) ++ clauseMaths c
  | .aliased _ c => clauseMaths c
  | .both cs => clauseMathsAll cs
  | .iffC p q => clauseMaths p ++ clauseMaths q
  | .orC p q => clauseMaths p ++ clauseMaths q
  | .xorC p q => clauseMaths p ++ clauseMaths q
  | .infinitelyMany np (some c) => clauseMaths c ++ (mathsOf np).filterMap Math.parseFormula
  | .infinitelyMany np none => (mathsOf np).filterMap Math.parseFormula
  | .solutions _ e _ => [e]
  | .under b c => (match b with
      | .every _ d => [d]
      | .many bs => bs.flatMap fun b' => match b' with | .every _ d => [d] | .ifCond φ => [φ] | _ => []
      | _ => []) ++ clauseMaths c
  | .forEveryNP c np => clauseMaths c ++ (mathsOf np).filterMap Math.parseFormula
  -- (with the sets of a signature, `there is a function $w\colon V\to\mathbb{R}$`: `V` may be
  -- a set that the result binds)
  | .existsNP np _ (some c) => clauseMaths c ++ (mathsOf np).filterMap fun ts => Math.parseFormula ts <|> Math.parseSig ts
  | .existsNP np _ none => (mathsOf np).filterMap fun ts => Math.parseFormula ts <|> Math.parseSig ts
  | .existsNPs nps cs => clauseMathsAll cs ++ (nps.flatMap mathsOf).filterMap fun ts => Math.parseFormula ts <|> Math.parseSig ts
  | .countNP np _ _ (some c) => clauseMaths c ++ (mathsOf np).filterMap Math.parseFormula
  | .countNP np _ _ none => (mathsOf np).filterMap Math.parseFormula
  | .noneExist c => clauseMaths c
  | .firstOf a b => clauseMaths a ++ clauseMaths b
  | .iff p q => [p, q]
  | .compare l _ r => [l, r]
  | .stmtAt e => [e]
  | .inst _ e hs cs => e :: clauseMathsAll hs ++ clauseMathsAll cs
  | .fixesConsts op => [op]
  | .mapsInto op d e n => [op, d, e] ++ (n.map (·.2)).toList
  | .timesId op k d => [op, k, d]
  | .dependsFirst g m => [g, m]
  | .hasProps sm _ ms => sm :: ms
  | .firstObs g m => [g, m]
  -- (`$x$ is a minimizer of $f$`: the subject and the object)
  | .pred s _ o => (match s with | .math m => [m] | _ => []) ++ (match o with | .math m => [m] | _ => [])
  -- (`$x$ dominates $y$`: the subject and the object of a verb)
  | .verb s _ o _ _ => s :: o.toList
  | .npVerb _ cs => (mathsOf cs).filterMap Math.parseFormula
  | _ => []

/-- The formulas of several clauses (structural, so that the kernel evaluates it). -/
def clauseMathsAll : List Clause → List MT
  | [] => []
  | c :: cs => clauseMaths c ++ clauseMathsAll cs
end

/-- The generic constants of a formula (`C`, `C_m`, `C_{j,I}`): their names and the
variables of their indices. -/
def genericsOf (bases : List Codes) : Nat → MT → List (Codes × List Codes)
  | 0, _ => []
  | f + 1, m =>
    -- the implied constant of `\ll`, `\gg` and `O(…)` (`@ll`)
    let implied : List (Codes × List Codes) := match m with
      | .chain _ rs =>
        if bases.contains w!"@ll" && rs.any (fun (r, y) => r == .ll || r == .gg || r == .asymp ||
            (match y with | .app (.id [79]) [_] => true | _ => false)) then [(w!"@ll", [])] else []
      | _ => []
    implied ++
    match m with
    | .id k => if bases.contains k then [(k, [])] else []
    | .sub (.id k) i =>
      if bases.contains k then
        match symKey m with
        | some key => [(key, freeIds 64 [] i)]
        | none => []
      else genericsOf bases f i
    | _ => (mtChildren m).flatMap (genericsOf bases f)

/-- Binders, each universal or (`true`) existential with its domain as a conjunct. -/
def wrapMixed : List (BindInfo × Bool) → Tm → Tm
  | [], body => body
  | (b, isEx) :: bs, body =>
    let inner := wrapMixed bs body
    let p := b.pred.map fun p => Tm.app p (.loc 0)
    if isEx || b.name.head? == some 64 then .ex b.ty (match p with | some p => .and p inner | none => inner)
    else .all b.ty (match p with | some p => .imp p inner | none => inner)

/-- What a generic constant of a claim may depend on: the variables (its indices and the
dependencies its convention lists), whether the fixed data, the variables it must not
depend on, and whether its convention lists its dependencies. -/
structure GenSpec where
  allowed : List Codes
  fixedOk : Bool
  uniform : List Codes
  strict : Bool

/-- The binders with the generic constants: the binders a constant may depend on first
(its indices, the variables its convention names, the fixed data), each constant right
after the last of them, then the other binders, which it does not depend on. Where moving a
binder would change what a domain refers to, the binders keep their order and each
constant comes right after the last binder it may depend on; `none` if a constant would
then depend on a variable its convention excludes. -/
def placeGenerics (gens : List (BindInfo × GenSpec)) (bs : List BindInfo) (fixedNames : List Codes) :
    Option (List (BindInfo × Bool)) :=
  -- (a multi-index `I` stands for its components `I_1`, …)
  let component (a n : Codes) : Bool :=
    n.take (a.length + 1) == a ++ [95] && !(n.drop (a.length + 1)).isEmpty &&
      (n.drop (a.length + 1)).all fun c => 48 ≤ c && c ≤ 57
  let allows (s : GenSpec) (b : BindInfo) : Bool :=
    s.allowed.contains b.name || s.allowed.any (component · b.name) || (s.fixedOk && fixedNames.contains b.name)
  let isFront (b : BindInfo) : Bool := gens.any fun (_, s) => allows s b
  let dependent (b : BindInfo) : Bool := b.pred.any fun p => shift 1 0 p != p
  let firstRest := (List.range bs.length).find? fun i => !isFront bs[i]!
  -- a front binder after a rest binder, followed by a dependent rest binder
  let risky := (List.range bs.length).any fun i =>
    isFront bs[i]! && firstRest.any (· < i) &&
      ((List.range bs.length).any fun j => i < j && !isFront bs[j]! && dependent bs[j]!)
  let ordered := if !risky && !(bs.filter isFront).any dependent then
      bs.filter isFront ++ bs.filter fun b => !isFront b
    else bs
  let lastIdx (s : GenSpec) : Option Nat :=
    (List.range ordered.length).foldl (fun acc i => if allows s ordered[i]! then some i else acc) none
  let order := ((gens.filter fun (_, s) => (lastIdx s).isNone).map fun (g, _) => (g, true)) ++
    (List.range ordered.length).flatMap fun i =>
      (ordered[i]!, false) :: ((gens.filter fun (_, s) => lastIdx s == some i).map fun (g, _) => (g, true))
  -- each constant depends only on what it may depend on
  let ok := gens.all fun (g, s) =>
    match order.findIdx? (fun (b, ex) => ex && b.name == g.name) with
    | some p => (order.take p).all fun (b, ex) =>
        ex || allows s b || (!s.strict && !s.uniform.contains b.name)
    | none => true
  -- (a constant placed between two binders is one more variable in the scope of the later
  -- one: its domain refers to the binders before it past the constant, `Let $x\le\Delta$`
  -- after the constant of `\Delta`)
  let fix (pre : List (BindInfo × Bool)) (b : BindInfo) : BindInfo :=
    { b with pred := b.pred.map fun p => pre.reverse.zipIdx.foldl (fun p ((_, ex), j) => if ex then shift 1 j p else p) p }
  let order := (List.range order.length).map fun i =>
    let (b, ex) := order[i]!
    if ex then (b, ex) else (fix (order.take i) b, ex)
  if ok then some order else none

/-- The two sides `(smaller, larger)` of a single inequality. -/
def ineqSides : MT → Option (MT × MT)
  | .chain a [(r, b)] =>
    if r == .le || r == .lt then some (a, b)
    else if r == .ge || r == .gt then some (b, a)
    else none
  | _ => none

/-- The inequalities a claim about every element of a domain asserts: the formula, both
sides of `φ, equivalently ψ`, or the parts of a list. -/
def boundsOf : MT → List MT
  | .equiv x y => [x, y].filter (ineqSides · |>.isSome)
  | .conj xs => xs.filter (ineqSides · |>.isSome)
  | m => if (ineqSides m).isSome then [m] else []

/-- Does the clause speak about the latest inequality (`equality holds …`)? -/
def usesIneq : Clause → Bool
  | .equalityOn _ | .equalityWhen _ => true
  | .ifThen _ cl => usesIneq cl
  | .ifClause _ cl => usesIneq cl
  | _ => false

/-- The free variables of the latest inequality that a clause refers to. -/
def ineqFree (st : St) (cl : Clause) : List Codes :=
  if usesIneq cl then
    match st.lastIneq with
    | some (bs, m) => freeIds 64 (bs.map (·.name)) m
    | none => []
  else []

/-- The names of a formula that occur other than as the function of an application. -/
def bareIds : Nat → MT → List Codes
  | 0, _ => []
  | f + 1, m => match m with
    | .id n => [n]
    | .app (.id _) args => args.flatMap (bareIds f)
    | _ => (mtChildren m).flatMap (bareIds f)

mutual
/-- The domains of the binders inside a clause (`there is $x\in U$ such that …`,
`… for every $x\in U$`): a domain may be a set that the result binds. -/
def innerDoms : Clause → List MT
  | .thereIs b c | .under b c =>
    (match b with
      | .every _ d => [d]
      | .many bs => bs.filterMap fun b' => match b' with | .every _ d => some d | _ => none
      | _ => []) ++ innerDoms c
  | .scoped _ _ (some d) _ => [d]
  -- (the clauses about objects that exist: `there is a function $w$ such that … for every
  -- $v\in V$`)
  | .existsNP _ _ (some c) => innerDoms c
  | .existsNPs _ cs => innerDomsAll cs
  | _ => []
def innerDomsAll : List Clause → List MT
  | [] => []
  | c :: cs => innerDoms c ++ innerDomsAll cs
end

/-- Does a formula speak of the random pair of the result: an expectation `\mathbb{E}[…]`
or a condition that holds almost surely? -/
def usesRandomPair : Nat → MT → Bool
  | 0, _ => false
  | f + 1, m =>
    (match m with
      | .app (.id n) _ => n == w!"@rexp" || n == w!"@rae"
      | _ => false) || (mtChildren m).any (usesRandomPair f)

/-- The joint law of the random pair of the result, as a variable that formulas use: where
they speak of the pair (`\mathbb{E}[…]`, `almost surely`) or of the distribution function of
its first variable. -/
def lawIds (st : St) (ms : List MT) (ids : List Codes) : List Codes :=
  match st.randomPair with
  -- (a pair: the first variable alone is a random variable of the vocabulary, `randomVar`)
  | some (_, _, some _, df, _, _) =>
    if ms.any (usesRandomPair 64) || (match df with | some d => ids.contains d | none => false)
    then [w!"\\mathbb{P}"] else []
  | _ => []

/-- The free variables of a clause, its trailing definitions and the implicit
parameters of the definitions it uses (for the binders it inherits). -/
def clauseFree (st : St) (bound : List Codes) (cl : CClause) : List Codes :=
  let ms := clauseMaths cl.clause ++ cl.defs ++
    -- (only a letter that is a set bound before: the other domains are as they were)
    (innerDoms cl.clause).filterMap (fun d => match d with
      | .id n => if n.length == 1 then some d else none
      -- (`for every $(x,y)\in K$`: the set of pairs)
      | .app (.id tup) [d'] => if tup == w!"@tuplein" then some d' else none
      -- (`there is $p\in X\times Y$`: the product of two types or sets bound before)
      | .app (.id op) [_, _] => if op == w!"\\times" then some d else none
      | _ => none)
  let ids := ms.flatMap fun m => seqFree st bound m (freeIds 64 bound m)
  -- (`R` for `R(C)`, after `a copula $C$ with maximal correlation $R=R(C)$`, uses `C`; not
  -- the function `R` applied, `R(M_r)`)
  let abbrKeys := (ms.flatMap (bareIds 64)).eraseDups.flatMap fun n =>
    if !ids.contains n then [] else
    ((st.abbrevs.find? fun (e, k, _) => k == n && (e == st.curEnv || st.curProved == some e)).map (·.2.2)).getD []
  let law := lawIds st ms ids
  ids ++ law ++ abbrKeys ++ implicitVars st (ids ++ ms.flatMap (subKeys 64)) ++ ineqFree st cl.clause ++
    (ms.flatMap (subBaseVars st bound)) ++ notionVars st

/-- A piecewise formula that no piece covers is `0` there (for integrands). -/
def zeroElsewhere : Tm → Tm
  | .cases c v rest => .cases c v (zeroElsewhere rest)
  | .undef .real => .num 0
  | t => t

/-- The single inequality of a chain, for `with equality only at`. -/
def inequality : MT → Option MT
  | .chain x rs =>
    let terms := x :: rs.map (·.2)
    let idx := rs.findIdx? (fun r => r.1 == .le || r.1 == .lt || r.1 == .ge || r.1 == .gt)
    match idx with
    | some k =>
      if (rs.filter (fun r => r.1 == .le || r.1 == .lt || r.1 == .ge || r.1 == .gt)).length == 1 then
        match terms[k]?, terms[k+1]? with
        | some a, some b => some (.chain a [(.eq, b)])
        | _, _ => none
      else none
    | none => none
  | _ => none

/-- Record the binders and inequalities of a claim about every element of a domain. -/
def recordBounds (bs : List BindInfo) (body : MT) : M Unit := do
  let ms := boundsOf body
  if !ms.isEmpty then modify fun st => { st with lastBounds := some (bs, ms) }
  if (inequality body).isSome then modify fun st => { st with lastIneq := some (bs, body) }

def F := 100000

def prop (sc : Scope) (pf : PF) (m : MT) : M Tm := do
  let st ← get
  -- fields with a subscript in their name, as identifiers
  let m := if st.fields.any (fun (n, _) => n.contains 95) then Elab.fieldIds st.fields 64 m else m
  let (t, ty) ← term F sc pf m
  if ty == .prop then pure t else fail E.type

/-- The domain (type, predicate) of a point-free function formula such as `\nu-\rho`. -/
def pfDomain : Nat → MT → M (Option (Ty × Option Tm))
  | 0, _ => pure none
  | f + 1, m =>
    match m with
    | .id n => do
      match ← lookupGlob n with
      | some (_, g) => match g.ty with
        | .fn a _ => pure (some (a, (g.doms.head?).join))
        | _ => pure none
      | none => pure none
    | .minus x y | .add x y | .mul x y | .div x y => do
      match ← pfDomain f x with
      | some r => pure (some r)
      | none => pfDomain f y
    | .neg x => pfDomain f x
    | _ => pure none

def holdsAt (p : Option Tm) (x : Tm) : Tm := match p with | some p => .app p x | none => .tt

/-- A map `v ↦ body` used only on the points of a domain: its definedness
condition asks for the body only there. -/
def onDomain (p : Option Tm) : Tm → Tm
  | .lam t _ b => .lam t (holdsAt p (.loc 0)) b
  | t => t

/-- Resolve a relation object: a formula, or a named object (possibly introduced here). -/
def object (sc : Scope) (ty : Ty) : Obj → M Tm
  | .math (.mapsto pat body) => do
    match ty with
    | .fn a r => do let (t, _) ← Elab.lam F sc pat [a] (some r) body; pure t
    | _ => fail E.type
  | .math m => do let (t, mty) ← term F sc none m; coerce t mty ty
  | .named name none => do
    let some i := lookupWords (← get).named name | fail E.referent name.flatten
    pure (.glob i)
  | .named name (some (.mapsto pat body)) => do
    match ty with
    | .fn a r => do
      let (t, tty) ← Elab.lam F [] pat [a] (some r) body
      let i ← addGlob ⟨[], tty, [], false, 1⟩ t
      modify fun st => { st with named := st.named ++ [(name, i)] }
      pure (.glob i)
    | _ => fail E.type
  | _ => fail E.unsupported

/-- `$x$ is [a|an] PHRASE of $y$` with a modifier of the vocabulary whose phrase is
`PHRASE of $v$` (`$x$ is a local minimizer of $f$`, of the field `optimization`): its
predicate of `y` and `x`. -/
def vocabOf (sc : Scope) (s : Tm × Ty) (phrase : List Codes) (o : Obj) : M Tm := do
  let ws := match phrase with
    | a :: r => if a == w!"a" || a == w!"an" then r else phrase
    | [] => []
  -- `$a$ is a solution of the Fibonacci recurrence`: a modifier whose phrase goes on with
  -- the words of the object (and its formula, if it has one)
  if let .named nws om := o then
    let target : Phrase := ws.map PItem.w ++ [.w w!"of", .w w!"the"] ++ nws.map PItem.w ++ (if om.isSome then [.v] else [])
    let cands := (← get).vocab.mods.filter fun m => !m.prenominal && m.ty == s.2 && m.phrase == target
    let cs : List Chunk := (ws ++ [w!"of", w!"the"] ++ nws).map Chunk.w
    match ← theMeaning (fun (m : Modifier) => m.pred) (·.field) cs (cands.map (·, [])) with
    | some (m, _) =>
      match om with
      | none => return Tm.app m.pred s.1
      | some mt =>
        let t := (Notation.slotTys 1 m.pred).headD .real
        let v ← term F sc none mt
        let a ← slotArg v t
        return Notation.betaApply m.pred [a, s.1]
    | none => pure ()
  let target : Phrase := ws.map PItem.w ++ [.w w!"of", .v]
  let cands := (← get).vocab.mods.filter fun m => !m.prenominal && m.ty == s.2 && m.phrase == target
  let cs : List Chunk := ws.map Chunk.w
  match ← theMeaning (fun (m : Modifier) => m.pred) (·.field) cs (cands.map (·, [])) with
  | some (m, _) =>
    let .math mt := o | fail E.noun ((phrase.intersperse [32]).flatten)
    let t := (Notation.slotTys 1 m.pred).headD .real
    let v ← term F sc none mt
    let a ← slotArg v t
    pure (Notation.betaApply m.pred [a, s.1])
  | none =>
    -- `$H$ is a normal subgroup of $G$`: a noun with a complement
    if let .math mt := o then
      let nouns := (← get).vocab.nouns.filter fun n => n.ty == s.2 && !n.onDomain &&
        (n.sing == ws.map PItem.w || n.plural == ws.map PItem.w) &&
        (n.arg.any fun (pw, _, _) => pw.contains w!"of")
      if !nouns.isEmpty then
        let v ← term F sc none mt
        let fits := nouns.filter fun n => n.arg.any fun (_, aty, _) => aty == v.2 || aty == .real
        match fits with
        | [n] =>
          if let some (_, aty, rel) := n.arg then
            let a ← if aty == .real then Elab.asReal v else pure v.1
            return Tm.mkAnd (Notation.betaApply n.pred [s.1]) (Notation.betaApply rel [a, s.1])
        | _ => pure ()
    fail E.noun ((phrase.intersperse [32]).flatten)

def predicate (sc : Scope) (s : Tm × Ty) (phrase : List Codes) (o : Obj) : M Tm := do
  let some i := lookupWords (← get).preds phrase | vocabOf sc s phrase o
  let g := ((← get).globs[i]?).getD default
  match g.ty with
  | .fn _ (.fn b .prop) => do
    let ot ← object sc b o
    let (t, _) ← applyAll (.glob i) g.ty g.doms [s, (ot, b)]
    pure t
  | _ => fail E.type

/-- The subject of a predicate: a formula, or a sequence written by its terms (`$(a_n^2)$
converges to $0$`, `0` at the numbers that are no natural numbers, as the article's
sequences). -/
def subjTerm (sc : Scope) (s : MT) : M (Tm × Ty) := do
  -- (`the function $f(x)=x^2$ is differentiable at $0$`, `the map $x\mapsto|x|$ is even`: the
  -- real function of `x` on the line, its values defined where the claim uses them)
  if let .mapsto (.id v) body := s then
    return ← Elab.lam F sc (.id v) [.real] (some .real) body
  if let some i ← Elab.seqTermVar sc s then
    let b ← Elab.asReal (← term F ((i, .real) :: sc) none s)
    return (.lam .real .tt (.cases (.app (.prim .isNat) (.loc 0)) b (.num 0)), .fn .real .real)
  term F sc none s

def subjectTm (sc : Scope) : Subj → M (Tm × Ty)
  -- (`the function $f(x)=x^2$ is differentiable at $0$`: the real function of `x`, its values
  -- defined where the claim uses them)
  | .math (.mapsto (.id v) body) => Elab.lam F sc (.id v) [.real] (some .real) body
  | .math m => term F sc none m
  | .its name => do
    let some (s, sty) := (← get).subject | fail E.referent
    let some i := lookupWords (← get).ops name | fail E.noun ((name.intersperse [32]).flatten)
    let g := ((← get).globs[i]?).getD default
    applyAll (.glob i) g.ty g.doms [(s, sty)]

/-- Extremum statement: bound, attainment, uniqueness. -/
def extremumTm (sc : Scope) (isMax : Bool) (fm value : MT) (s : Tm × Ty) : M (Tm × Ty × Option Tm) := do
  let some (ty, p) ← pfDomain 16 fm | fail E.unsupported
  let s' ← coerce s.1 s.2 ty
  let inner := (w!"", ty) :: sc
  let fx ← asReal (← term F inner (some (.loc 0, ty)) fm)
  let mx ← asReal (← term F inner none value)
  let bound := Tm.all ty (.imp (holdsAt p (.loc 0)) (if isMax then .le fx mx else .le mx fx))
  let fs ← asReal (← term F sc (some (s', ty)) fm)
  let ms ← asReal (← term F sc none value)
  let attained := Tm.and (holdsAt p s') (.eq fs ms)
  let unique := Tm.all ty (.imp (holdsAt p (.loc 0)) (.imp (.eq fx mx) (.eq (.loc 0) (shift 1 0 s'))))
  pure (.and bound (.and attained unique), ty, p)

def attainsOnly (sc : Scope) (ex : Extremum) (s : Tm × Ty) (withAttained : Bool) : M Tm := do
  let some (ty, p) ← pfDomain 16 ex.f | fail E.unsupported
  let s' ← coerce s.1 s.2 ty
  let inner := (w!"", ty) :: sc
  let fx ← asReal (← term F inner (some (.loc 0, ty)) ex.f)
  let mx ← asReal (← term F inner none ex.value)
  let unique := Tm.all ty (.imp (holdsAt p (.loc 0)) (.imp (.eq fx mx) (.eq (.loc 0) (shift 1 0 s'))))
  if withAttained then
    let fs ← asReal (← term F sc (some (s', ty)) ex.f)
    let ms ← asReal (← term F sc none ex.value)
    pure (.and (.and (holdsAt p s') (.eq fs ms)) unique)
  else pure unique

def findExtremum (env : Nat) (isMax : Bool) : M Extremum := do
  let st ← get
  match st.extrema.find? (fun (e, x) => e == env && x.isMax == isMax) with
  | some (_, x) => pure x
  | none => fail E.referent

structure SentCtx where
  ctx : Context
  /-- Environment index of the result a proof proves. -/
  target : Nat
  idx : Nat

def claimRole (c : SentCtx) : Role :=
  match c.ctx.kind with
  | .result _ => .statement c.ctx.env
  | .proof => .step c.ctx.env
  | .text => .text

/-- Premise claim ids for citing a label (definitions contribute none). -/
def citeClaims (l : Codes) : M (List Nat) := do
  let st ← get
  match st.labels.lookup l with
  | some cs => pure cs
  | none => if st.defLabels.contains l || l.head? == some 167 then pure [] else fail E.label l

def addLabels (ls : List Codes) (claims : List Nat) (isDef : Bool) : M Unit := do
  for l in ls do
    modify fun st =>
      let st := if isDef then { st with defLabels := st.defLabels ++ [l] } else st
      match st.labels.lookup l with
      | some cs => { st with labels := st.labels.map fun (k, v) => if k == l then (k, cs ++ claims) else (k, v) }
      | none => { st with labels := st.labels ++ [(l, claims)] }

/-- A proposition that says nothing: `⊤`, and conjunctions of it. -/
def saysNothing : Tm → Bool
  | .tt => true
  | .and p q => saysNothing p && saysNothing q
  | _ => false

/-- A proposition that says only that objects of declared kinds exist, whatever is
given: `∃ x ∈ K, ⊤` after quantifiers and hypotheses. It holds as soon as the kinds
have elements. -/
def existsOnly (declared : Nat → Bool) : Tm → Bool
  | .all _ b => existsOnly declared b
  | .imp _ q => existsOnly declared q
  | .ex (.base k) b => declared k && (saysNothing b || existsOnly declared b)
  | _ => false

/-- The variables of `names` that a hypothesis is about. -/
def hypAbout (names : List Codes) (h : Hyp) : List Codes :=
  -- (a hypothesis about all elements of a set, `… for all $a\in A$`, is about the set too)
  let over (cl : Clause) : List MT := match cl with
    | .scoped _ _ d _ => d.toList
    | _ => []
  (((clauseMaths h.clause ++ over h.clause).flatMap fun m => freeIds 64 [] m ++ subKeys 64 m).filter names.contains).eraseDups

/-- The condition of a variable (`.loc 0`, and `.loc 1` in the condition of its binder) that some
object always meets: a number of a kind, from a bound on (`an integer $n\ge2$`), or a set that is
written by its elements (`$T=(V,E)$`: `E` is the set of edges of `T`). Nothing is lost with such a
condition where nothing uses the variable. -/
def alwaysSome : Nat → Tm → Bool
  | 0, _ => false
  | f + 1, t =>
    let self (d : Nat) (x : Tm) : Bool := x == .loc d || x == .loc (d + 1)
    let free (d : Nat) (x : Tm) : Bool := !occursLoc d x && !occursLoc (d + 1) x
    match Notation.headBeta 4 t with
    | .tt => true
    | .app (.prim .isInt) x | .app (.prim .isNat) x | .le (.num _) x | .lt (.num _) x => self 0 x
    | .and p q => alwaysSome f p && alwaysSome f q
    | .all _ (.iff (.app x (.loc 0)) r) => self 1 x && free 1 r
    | .all _ (.all _ (.iff (.app (.app x (.loc 1)) (.loc 0)) r)) => self 2 x && free 2 r
    | _ => false

/-- What the result in force says of objects that a claim with the variables `vars` does not use
(`Claim.without`): the conditions of their binders, and the hypotheses about them alone. Not the
types, whose structures a claim without them does not need, and not what an earlier claim
opened. -/
def saidWithout (st : St) (vars : List Codes) : List (Nat × List Codes) :=
  let conditioned (b : BindInfo) : Bool := match b.pred with
    | none => false
    | some (.lam _ .tt c) => !alwaysSome 8 c
    | some _ => true
  let bs := st.envBinders.filter fun b => !vars.contains b.name && !st.openBinders.contains b &&
    conditioned b && b.name.take 2 != [92, 64] && (match b.ty with | .kind _ => false | _ => true)
  let hs := st.envHyps.filterMap fun h =>
    let ns := hypAbout (st.envBinders.map (·.name)) h
    if h.heading || h.contra || ns.isEmpty || ns.any vars.contains then none else some (h.sent + 1, ns)
  bs.map (fun b => (0, [b.name])) ++ hs

/-- Record a claim of the current sentence (with premises for proof steps). A sentence
that says only that an object of a noun exists which the article does not define
(`There is a graph $G$.`, `For every graph $G$ there is a tree $T$.`) is not a claim:
such a kind is assumed to have an element, so the sentence would be verified by the
assumption. -/
def emit (c : SentCtx) (body : Tm) (cites : List Codes) (vars? : Option (List Codes) := none)
    (used? : Option (List Codes) := vars?) (sources : List Nat := []) : M Nat := do
  let st ← get
  let vars := vars?.getD []
  if existsOnly (fun k => st.vocab.typeLean[k]?.any fun (n, _) => Vocab.isDeclaredName n) body then
    fail E.finding w!"that such an object exists is not checked: a noun that the article does not define is assumed to have an element"
  match c.ctx.kind with
  | .proof => do
    let cited ← cites.mapM citeClaims
    let allCites := (st.proofCites ++ cited.flatten).eraseDups
    let premises := (allCites ++ st.proofSteps).eraseDups
    let refuted := st.envHyps.any (·.contra)
    let id ← addClaim { sent := c.idx, body := body, role := .step c.ctx.env, cites := cites, premises := premises, refuted := refuted, vars := vars, hypothesisSources := sources }
    modify fun st => { st with proofCites := allCites, proofSteps := st.proofSteps ++ [id], hypUsed := true }
    pure id
  | _ => do
    discard <| cites.mapM citeClaims
    modify fun st => { st with hypUsed := true }
    let refuted := st.envHyps.any (·.contra)
    addClaim { sent := c.idx, body := body, role := claimRole c, cites := cites, premises := [], refuted := refuted, vars := vars
               hypothesisSources := sources, without := match c.ctx.kind with | .result _ => used?.map (saidWithout st) | _ => none }

/-! ## Definition sentences -/

/-- Registered operation names: the name as written, and without a final `of`. -/
def registerOp (name : List Codes) (i : Nat) : M Unit := do
  let base := match name.reverse with
    | w :: r => if w == w!"of" then r.reverse else name
    | [] => name
  let names := [name, base].eraseDups.filter (!·.isEmpty)
  modify fun st => { st with ops := st.ops ++ names.map (·, i) }

/-- The head of a defining left-hand side: the defined key, whether it is a
family, and its explicit arguments. -/
def defHead (binder : Codes) : MT → M (Codes × Bool × List Codes)
  | .app h args => do
    let names ← args.mapM fun a => match a with | .id n => pure n | _ => fail E.unsupported
    match h with
    | .id k => if names == [binder] then pure (k, false, []) else fail E.unsupported k
    | .sup (.id x) (.id d) => if x == binder then pure (w!"^" ++ d, false, names) else fail E.unsupported
    -- (`C_1^*(u,v)`: a decoration with a number below)
    | .sup (.sub (.id x) (.num n)) (.id d) =>
      if x == binder then pure (w!"^" ++ d ++ w!"_" ++ (Nat.toDigits 10 n).map Char.toNat, false, names)
      else fail E.unsupported
    | .hat (.id x) => if x == binder then pure (w!"\\widehat", false, names) else fail E.unsupported
    | .sub (.id k) (.id x) => if x == binder then pure (k, true, names) else fail E.unsupported
    | _ => fail E.unsupported
  | .sup (.id x) (.id d) => if x == binder then pure (w!"^" ++ d, false, []) else fail E.unsupported
  | .hat (.id x) => if x == binder then pure (w!"\\widehat", false, []) else fail E.unsupported
  | .sub (.id k) (.id x) => if x == binder then pure (k, true, []) else fail E.unsupported
  | _ => fail E.unsupported

def argTypes : Ty → Nat → List Ty
  | _, 0 => []
  | .fn a b, n + 1 => a :: argTypes b n
  | _, _ => []

/-- Claims `a₁ R₁ a₂ R₂ …` after a definition `X := a₁`, pairwise, under binders. -/
def chainClaims (sc : Scope) (first : MT) (rest : List (Rel × MT)) : M (List Tm) := do
  let rec go : MT → List (Rel × MT) → M (List Tm)
    | _, [] => pure []
    | a, (r, b) :: more => do
      let ta ← term F sc none a
      let tb ← term F sc none b
      let p ← relTm r ta tb
      pure (p :: (← go b more))
  go first rest

/-- `For a N $x$, the NAME is DEF`. -/
def defItem (c : SentCtx) (b : BindInfo) (it : DefItem) : M (List Nat × List Nat) := do
  let bty := b.ty
  -- `For a copula $C$, Spearman's rho is DISPLAY` with `\rho(C)=…` for a symbol `\rho`
  -- that is not defined: the display defines it
  let st0 ← get
  let defn := match it.defn with
    | .chain (.app (.id f) args) ((.eq, rhs) :: more) =>
      if !args.isEmpty && args.all (fun a => match a with | .id _ => true | _ => false) &&
          !(st0.globs.any fun g => g.key == f) && (Elab.builtinConst f).isNone
      then MT.chain (.app (.id f) args) ((.defeq, rhs) :: more) else it.defn
    | d => d
  match defn with
  | .chain lhs ((.defeq, rhs) :: more) => do
    let (key, family, args) ← defHead b.name lhs
    let ats := match bty with
      | .fn _ _ => argTypes bty args.length
      | _ => []
    if ats.length != args.length then fail E.type
    let sc := ((args.zip ats).reverse) ++ [(b.name, bty)]
    let (body, rty) ← term F sc none rhs
    let value := Tm.lam bty (holdsAt b.pred (.loc 0)) (lamWrap ats body)
    let ty := Ty.fn bty (tyWrap ats rty)
    let i ← addGlob ⟨key, ty, b.pred :: ats.map (fun _ => none), family, 1⟩ value
    registerOp it.name i
    let cs ← chainClaims sc rhs more
    let bs := b :: (args.zip ats).map fun (n, t) => ⟨n, t, none⟩
    let ids ← cs.mapM fun p => emit c (wrap bs p) []
    addLabels it.labels ids true
    pure ([i], ids)
  | .mapsto pat body => do
    -- an operation named by its noun, e.g. `the copula associated with γ`
    let nouns := (← get).nouns
    let some ni := it.name.findSome? (fun w => nouns.lookup [w]) | fail E.noun
    let gty : Option Ty := ((← get).globs[ni]?).map (·.ty)
    let elemTy ← match gty with
      | some (.fn a .prop) => pure a
      | _ => fail E.type
    let ats := argTypes elemTy (match pat with | .tuple vs => vs.length | _ => 1)
    let (lt, lty) ← Elab.lam F [(b.name, bty)] pat ats (some .real) body
    let value := Tm.lam bty (holdsAt b.pred (.loc 0)) lt
    let i ← addGlob ⟨[], .fn bty lty, [b.pred], false, 1⟩ value
    registerOp it.name i
    pure ([i], [])
  | _ => fail E.unsupported

/-- One branch of a piecewise definition of `f`, in the scope of its argument `x`:
the condition under which it applies and its value. A parametric piece also
defines its parameter family (the `where` part). -/
def defBranch (f : Codes) (aty cty : Ty) : DefPiece → M (Tm × Tm)
  -- f(x) := rhs [, x ∈ D]
  | .formula (.chain (.app (.id f') [.id x]) [(.defeq, rhs)]) => do
    if f != f' then fail E.unsupported
    let (v, vty) ← term F [(x, aty)] none rhs
    pure (.tt, ← coerce v vty cty)
  | .formula (.conj [.chain (.app (.id f') [.id x]) [(.defeq, rhs)], .chain (.id x') [(.mem, d)]]) => do
    if f != f' || x != x' then fail E.unsupported
    let (v, vty) ← term F [(x, aty)] none rhs
    let cnd ← Elab.term.member F [(x, aty)] (.loc 0, aty) d
    pure (cnd, ← coerce v vty cty)
  -- (the same piece as a display with its range after it is parsed: the range binds `x`)
  | .formula (.quant true [x'] d (.chain (.app (.id f') [.id x]) [(.defeq, rhs)])) => do
    if f != f' || x != x' then fail E.unsupported
    let (v, vty) ← term F [(x, aty)] none rhs
    let cnd ← Elab.term.member F [(x, aty)] (.loc 0, aty) d
    pure (cnd, ← coerce v vty cty)
  -- f(c) := v for a constant c
  | .formula (.chain (.app (.id f') [a]) [(.defeq, rhs)]) => do
    if f != f' then fail E.unsupported
    let some at_ := Elab.constMT a | fail E.unsupported
    let (v, vty) ← term F [] none rhs
    let v ← coerce v vty cty
    let xr ← coerce (.loc 0) aty .real
    pure (.eq xr at_, shift 1 0 v)
  -- on D, parametrically by f(e_b) := g(b), b ∈ P, where e_b := h(b) [, b ∈ P']
  | .param d (.conj items) => do
    match items with
    | .chain (.app (.id f') [.sub (.id e) (.id b)]) [(.defeq, g)] :: .chain (.id b1) [(.mem, pdom)] ::
        .text wh :: .chain (.sub (.id e') (.id b2)) [(.defeq, h)] :: rest => do
      if f != f' || e != e' || b != b1 || b != b2 || wh != w!"where" then fail E.unsupported
      let edom ← match rest with
        | [] => pure pdom
        | [.chain (.id b3) [(.mem, d2)]] => if b3 == b then pure d2 else fail E.unsupported
        | _ => fail E.unsupported
      -- the family e_b on its domain
      let (_, epred) ← domainOf true edom
      let (hv, hty) ← term F [(b, .real)] none h
      let hv ← coerce hv hty .real
      let ie ← addGlob ⟨e, .fn .real .real, [epred], true, 1⟩ (.lam .real (holdsAt epred (.loc 0)) hv)
      -- the value at x: the y with x = e_b and y = g(b) for some b ∈ P
      let (_, ppred) ← domainOf true pdom
      let sc : Scope := [(b, .real), (w!"", cty), (w!"", aty)]
      let (gv, gty) ← term F sc none g
      let gv ← coerce gv gty cty
      let eb := Tm.guard (holdsAt epred (.loc 0)) (.app (.glob ie) (.loc 0))
      let xr ← coerce (.loc 2) aty .real
      let body := Tm.ex .real (Elab.conjAll [holdsAt ppred (.loc 0), .eq eb xr, .eq (.loc 1) gv])
      let cnd ← Elab.term.member F [(w!"", aty)] (.loc 0, aty) d
      pure (cnd, .the cty body)
    | _ => fail E.unsupported
  | _ => fail E.unsupported

/-- `define $f:A\to B$ by PIECES [and observe that φ for every x∈A]`: `f` is the
function on `A` given by its pieces (point values, formulas on subdomains and
parametric pieces), each applying where its condition holds; it is defined only
where some piece applies. Its values lie in `B` (a claim). -/
def defBy (c : SentCtx) (sg : MT) (pieces : List DefPiece) (labels : List Codes)
    (observe : Option (MT × List Codes × MT)) : M (List Nat × List Nat) := do
  match sg with
  | .sig (.id f) dom cod => do
    let (cty, cpred) ← domainOf true cod
    -- `f(x,y)\coloneqq e` on `\mathbb{R}^2` or `A\times B`: a curried function
    let ds ← domainsOf true dom
    if ds.length ≥ 2 then
      match pieces with
      | [.formula (.chain (.app (.id f') args) [(.defeq, rhs)])] => do
        if f != f' || args.length != ds.length then fail E.unsupported
        let names ← args.mapM fun a => match a with | .id n => pure n | _ => fail E.unsupported
        let bs : List BindInfo := (names.zip ds).map fun (n, (t, p)) => ⟨n, t, p⟩
        let start := (← get).globs.length
        let sc : Scope := (bs.map fun b => (b.name, b.ty)).reverse
        let (body, bty) ← term F sc none rhs
        let body ← coerce body bty cty
        let value := bs.foldr (fun b t => Tm.lam b.ty (holdsAt b.pred (.loc 0)) t) body
        let i ← addGlob ⟨f, tyWrap (ds.map (·.1)) cty, ds.map (·.2), false, 1⟩ value
        modify fun st => { st with params := st.params ++ [(i, names)] }
        let k := bs.length
        let applied := (List.range k).foldl (fun acc j => Tm.app acc (.loc (k - 1 - j))) (Tm.glob i)
        let ids ← match cpred with
          | some p => pure [← emit c (wrap bs (.app p applied)) []]
          | none => pure []
        addLabels labels ids true
        return ((List.range (i + 1 - start)).map (· + start), ids)
      | _ => fail E.unsupported
    let (aty, apred) ← domainOf true dom
    let start := (← get).globs.length
    let body ← match pieces with
      | [.formula (.chain (.app (.id f') [.id x]) [(.defeq, rhs)])] => do
        if f != f' then fail E.unsupported
        let (body, bty) ← term F [(x, aty)] none rhs
        coerce body bty cty
      | _ => do
        let bs ← pieces.mapM (defBranch f aty cty)
        pure (bs.foldr (fun (cnd, v) acc => Tm.cases cnd v acc) (.undef cty))
    let value := Tm.lam aty (holdsAt apred (.loc 0)) body
    let i ← addGlob ⟨f, .fn aty cty, [apred], false, 1⟩ value
    let applied := Tm.guard (holdsAt apred (.loc 0)) (.app (.glob i) (.loc 0))
    let codomain := match cpred with
      | some p => [Tm.all aty (.imp (holdsAt apred (.loc 0)) (.app p applied))]
      | none => []
    let ids ← codomain.mapM fun p => emit c p []
    let obs ← match observe with
      | some (φ, vs, d) => do
        let bs ← binderInfos (.every vs d)
        let p ← prop (scopeOf bs) none φ
        pure [← emit c (wrap bs p) []]
      | none => pure []
    addLabels labels (ids ++ obs) true
    pure ((List.range (i + 1 - start)).map (· + start), ids ++ obs)
  | _ => fail E.unsupported

/-- The key and the index variable of a family's name: `f_b` is `f`, `R_b^-` is
`R^-` and `T^0_q` (that is, `T_q^0`) is `T^0`. -/
def familyKey : MT → Option (Codes × Codes)
  | .sub (.id f) (.id p) => some (f, p)
  | .sup (.sub (.id f) (.id p)) (.id s) => some (f ++ w!"^" ++ s, p)
  | .sup (.sub (.id f) (.id p)) (.num n) => some (f ++ w!"^" ++ (Nat.toDigits 10 n).map Char.toNat, p)
  | _ => none

/-- `For $b\in B$, define $f_b:A\to C$ by DISPLAY.`: the family `b ↦ f_b`, a map of
`A` for every `b`, with the claim that it takes values in `C`. -/
def defByFamily (c : SentCtx) (b : BindInfo) (sg : MT) (pieces : List DefPiece) (labels : List Codes) :
    M (List Nat × List Nat) := do
  match sg with
  | .sig name dom cod => do
    let some (f, p) := familyKey name | fail E.unsupported
    if p != b.name then fail E.unsupported
    let (aty, apred) ← domainOf true dom
    let (cty, cpred) ← domainOf true cod
    let (x, rhs) ← match pieces with
      | [.formula (.chain (.app lhs [.id x]) [(.defeq, rhs)])] =>
        if familyKey lhs == some (f, p) then pure (x, rhs) else fail E.unsupported
      | _ => fail E.unsupported
    let sc : Scope := [(x, aty), (b.name, b.ty)]
    let (body, bty) ← term F sc none rhs
    let body ← coerce body bty cty
    let value := Tm.lam b.ty (holdsAt b.pred (.loc 0)) (.lam aty (holdsAt apred (.loc 0)) body)
    let i ← addGlob ⟨f, .fn b.ty (.fn aty cty), [b.pred, apred], true, 1⟩ value
    let ids ← match cpred with
      | some q => do
        let applied := Tm.guard (holdsAt b.pred (.loc 1))
          (Tm.guard (holdsAt apred (.loc 0)) (Tm.app (.app (.glob i) (.loc 1)) (.loc 0)))
        pure [← emit c (wrap [b, ⟨x, aty, apred⟩] (.app q applied)) []]
      | none => pure []
    addLabels labels ids true
    pure ([i], ids)
  | _ => fail E.unsupported

/-- `For B, the NAME $f_c:A\to B$ reads DISPLAY`. -/
def defReads (c : SentCtx) (b : BindInfo) (sg disp : MT) (labels : List Codes) : M (List Nat × List Nat) := do
  match sg, disp with
  | .sig (.sub (.id f) (.id p)) dom cod, .chain (.app (.sub (.id f') (.id p')) [.id x]) ((.defeq, rhs) :: more) => do
    if f != f' || p != b.name || p' != b.name then fail E.unsupported
    let (aty, apred) ← domainOf false dom
    let (cty, cpred) ← domainOf false cod
    if cpred.isSome then fail E.unsupported
    let sc : Scope := [(x, aty), (b.name, b.ty)]
    let (body, bty) ← term F sc none rhs
    let body' ← coerce body bty cty
    let value := Tm.lam b.ty (holdsAt b.pred (.loc 0)) (.lam aty (holdsAt apred (.loc 0)) body')
    let i ← addGlob ⟨f, .fn b.ty (.fn aty cty), [b.pred, apred], true, 1⟩ value
    let cs ← chainClaims sc rhs more
    let ids ← cs.mapM fun q => emit c (wrap [b, ⟨x, aty, apred⟩] q) []
    addLabels labels ids true
    pure ([i], ids)
  | _, _ => fail E.unsupported

/-- `NAME is denoted by $S$`: binds the symbol `S` to a named notion of the
vocabulary (`Lebesgue measure on $[0,1]$`). -/
def denotedBy (name : List Chunk) (sym : MT) : M (List Nat × List Nat) := do
  let key ← match sym with | .id k => pure k | _ => fail E.finding w!"the symbol a sentence defines is a name ($X$, $d_0$, $\\Gamma$) or a function of variables ($f(x,y)$)"
  let V := (← get).vocab
  let cands := V.notions.filterMap fun n => match matchPhrase n.name name with
    | some (none, []) => some (n, [])
    | _ => none
  match ← theMeaning (fun (n : Notion) => (n.ty, n.value)) (·.field) name cands with
  | some (n, _) => do
    let i ← addGlob ⟨key, n.ty, [], false, 1⟩ n.value
    pure ([i], [])
  | none => fail E.noun (((wordsOf name).intersperse [32]).flatten)

/-- Is a function or a family that a sentence of this context defines local to its
environment? One defined inside a result or a proof is; one defined in the running text
or in a definition environment (`\begin{definition}`) is a symbol of the article. -/
def localDef (c : SentCtx) : Bool := match c.ctx.kind with
  | .text => false
  | .result n => n != w!"definition"
  | _ => true

/-- The definition `g` with the arguments `all` and the right-hand side `rhs`, which may
use the symbol that it defines: `a_n\coloneqq 2a_{n-1}+1`. Such a recursive definition
describes its function: the one function `F` with `F(x) = e(F, x)` at every point `x`
of the domain (and, so that there is one, `0` elsewhere, where the symbol is never
read). That exactly one such function exists is the definedness of the definition; its
right-hand side is read as it stands, so `a_{n-1}` asks that `n-1` lies in the domain.

The values that a sequence was given before (`Let $a_0\coloneqq 1$`) belong to it: its
domain is then the stated one together with these indices. -/
def recDef (g : Glob) (all : List BindInfo) (rhs : MT) : M (Nat × Ty) := do
  let sc : Scope := (all.map fun b => (b.name, b.ty)).reverse
  let lams := fun (bs : List BindInfo) (v : Tm) =>
    bs.foldr (fun b t => Tm.lam b.ty (holdsAt b.pred (.loc 0)) t) v
  let st ← get
  match ← tryCatch (Sum.inl <$> term F sc none rhs) (fun e => pure (Sum.inr e)) with
  | .inl (v, vty) =>
    let i ← addGlob { g with ty := all.foldr (fun b t => Ty.fn b.ty t) vty, doms := all.map (·.pred) } (lams all v)
    pure (i, vty)
  | .inr e =>
    let own := e.code == E.undefined && e.detail == g.key && !g.key.isEmpty
    if !own || all.isEmpty then throw e
    if all.any (·.ty != .real) then
      fail E.finding (w!"the definition of " ++ g.key ++ w!" uses " ++ g.key ++ w!" itself: a recursive definition has numbers as its arguments")
    set st
    let n := all.length
    -- the values given before: `a_0`, `a_1`
    let bases : List (Nat × Nat) :=
      if n != 1 || !g.family then [] else
      st.globs.zipIdx.filterMap fun (o, j) =>
        let ds := o.key.drop (g.key.length + 1)
        if visibleIn st j && !o.family && o.ty == .real && (st.implicits.lookup j).isNone &&
            o.key.take (g.key.length + 1) == g.key ++ [95] && !ds.isEmpty && ds.all (fun c => 48 ≤ c && c ≤ 57) then
          some (ds.foldl (fun a c => a * 10 + (c - 48)) 0, j)
        else none
    let all' : List BindInfo := match all, bases with
      | [b], _ :: _ =>
        match b.pred with
        | some p => [{ b with pred := some (.lam .real .tt
            (bases.foldr (fun (k, _) t => Tm.or (.eq (.loc 0) (.num k)) t) (.app (Tm.shift 1 0 p) (.loc 0)))) }]
        | none => all
      | _, _ => all
    let ty := all.foldr (fun b t => Ty.fn b.ty t) Ty.real
    let i ← addGlob { g with ty, doms := all'.map (·.pred) } (lams all' (.undef .real))
    let (v, vty) ← tryCatch (term F sc none rhs) fun e' => do set st; throw e'
    if vty != .real then
      fail E.finding (w!"the definition of " ++ g.key ++ w!" uses " ++ g.key ++ w!" itself: a recursive definition has numbers as its values")
    let fapp := (List.range n).foldl (fun f k => Tm.app f (.loc (n - 1 - k))) (Tm.loc n)
    let dom := fun (bs : List BindInfo) => bs.zipIdx.foldr
      (fun (b, k) t => Tm.mkAnd (Tm.shift (n - 1 - k) 0 (holdsAt b.pred (.loc 0))) t) Tm.tt
    let d := dom all
    let d' := dom all'
    let step := if d == .tt then Tm.eq fapp (Tm.abstractGlob i n v) else Tm.imp d (.eq fapp (Tm.abstractGlob i n v))
    let parts := bases.map (fun (k, j) => Tm.imp (.eq (.loc 0) (.num k)) (.eq fapp (.glob j))) ++ [step] ++
      (if d' == .tt then [] else [Tm.imp (.not d') (.eq fapp (.num 0))])
    let inner := parts.foldr Tm.mkAnd Tm.tt
    let body := all.foldr (fun b t => Tm.all b.ty t) inner
    let value := lams all' ((List.range n).foldl (fun f k => Tm.app f (.loc (n - 1 - k))) (Tm.the ty body))
    modify fun st => { st with values := st.values.set i value }
    pure (i, .real)

/-- `For B, set $X_p\coloneqq e [\in D]$` or `$f(p)\coloneqq e$`. -/
def setDefSimple (c : SentCtx) (b : BindInfo) (m : MT) : M (List Nat × List Nat) := do
  match m with
  | .chain lhs ((.defeq, rhs) :: more) => do
    let (key, family) ← match lhs with
      | .sub (.id k) (.id p) => if p == b.name then pure (k, true) else fail E.unsupported
      -- `f(x)\coloneqq e`: a function of the binder's variable
      | .app (.id k) [.id p] => if p == b.name then pure (k, false) else fail E.unsupported
      -- `r_-(b)\coloneqq e`, `\eta_\pm(x)\coloneqq e`: a decorated name
      | .app h [.id p] =>
        match p == b.name, Elab.symKey h with
        | true, some k => pure (k, false)
        | _, _ => fail E.unsupported
      | _ => fail E.unsupported
    let sc : Scope := [(b.name, b.ty)]
    let (i, vty) ← recDef ⟨key, .fn b.ty .real, [b.pred], family, 1⟩ [b] rhs
    let x : Tm × Ty := (.guard (holdsAt b.pred (.loc 0)) (.app (.glob i) (.loc 0)), vty)
    let ps ← more.mapM fun (r, y) => do
      if r == .mem then Elab.term.member F sc x y
      else do relTm r x (← term F sc none y)
    let ids ← ps.mapM fun p => emit c (wrap [b] p) []
    pure ([i], ids)
  | _ => fail E.unsupported

/-- `For B, set $X_p\coloneqq e [\in D]$`: a family on the binder's domain, and the
claims of the rest of the chain. -/
def setDef (c : SentCtx) (b : BindInfo) (m : MT) : M (List Nat × List Nat) := do
  -- `For a NOUN $C$, set $C^\top(u,v)\coloneqq C(v,u)$`: an operation on the binder's
  -- variable, as `the transpose of $C$ is …`
  let onBinder : MT → Bool := fun h => match h with
    | .sup (.id x) (.id _) | .hat (.id x) | .sup (.sub (.id x) (.num _)) (.id _) => x == b.name
    | _ => false
  match m with
  | .chain (.app h _) ((.defeq, _) :: _) =>
    if onBinder h then defItem c b ⟨[], m, []⟩ else setDefMain m
  | .chain h ((.defeq, _) :: _) =>
    if onBinder h then defItem c b ⟨[], m, []⟩ else setDefMain m
  | _ => setDefMain m
where setDefMain (m : MT) : M (List Nat × List Nat) := do
  match m with
  -- `f_p(x,…)\coloneqq e`, `R_p^-(z)\coloneqq e`: a family with further real
  -- arguments; `z_-(x)\coloneqq e`, `c\coloneqq e`: a symbol that does not show `p`,
  -- whose implicit parameter `p` is supplied from the scope at each use
  | .chain lhs ((.defeq, rhs) :: more) =>
    let (hd, args) := match lhs with
      | .app h as => (h, as)
      | _ => (lhs, [])
    let names := args.filterMap fun a => match a with | .id n => some n | _ => none
    let simple := match lhs with
      | .sub (.id _) (.id p) => p == b.name
      | .app (.id _) [.id p] => p == b.name
      | _ => false
    if simple || names.length != args.length || names.contains b.name then setDefSimple c b m else do
    let (key, family) ← match hd with
      | .sub (.id k) (.id p) =>
        if p == b.name then pure (k, true) else
        match Elab.symKey hd with | some k' => pure (k', false) | none => fail E.unsupported
      | .sup (.sub (.id k) (.id p)) (.id s) => if p == b.name then pure (k ++ w!"^" ++ s, true) else fail E.unsupported
      | .id k => pure (k, false)
      | _ => match Elab.symKey hd with | some k' => pure (k', false) | none => fail E.unsupported
    if !more.isEmpty && !args.isEmpty then fail E.unsupported
    let ats := names.map fun _ => Ty.real
    let sc : Scope := (names.zip ats).reverse ++ [(b.name, b.ty)]
    let (v, vty) ← term F sc none rhs
    let argDoms := naturalPreds (ats.map (·, none)) v
    let value := Tm.lam b.ty (holdsAt b.pred (.loc 0)) (lamWrapD argDoms v)
    let i ← addGlob ⟨key, .fn b.ty (tyWrap ats vty), b.pred :: argDoms.map (·.2), family, 1⟩ value
    if !family then modify fun st => { st with implicits := st.implicits ++ [(i, [b.name])] }
    let x : Tm × Ty := (.guard (holdsAt b.pred (.loc 0)) (.app (.glob i) (.loc 0)), vty)
    let sc1 : Scope := [(b.name, b.ty)]
    let ps ← more.mapM fun (r, y) => do
      if r == .mem then Elab.term.member F sc1 x y
      else do relTm r x (← term F sc1 none y)
    let ids ← ps.mapM fun p => emit c (wrap [b] p) []
    pure ([i], ids)
  | _ => fail E.unsupported

/-- The fixed variable (`fix $b\in B$` earlier in the section) that the subscript of a
definition's symbol names, as in `Set $R_b^-(z)\coloneqq …$`. -/
def fixedFor (c : SentCtx) (m : MT) : M (Option BindInfo) := do
  let lhs := match m with | .chain l _ => l | _ => m
  let hd := match lhs with | .app h _ => h | h => h
  let v := match hd with
    | .sub (.id _) (.id p) => some p
    | .sup (.sub (.id _) (.id p)) _ => some p
    | _ => none
  match v with
  | some p => pure (((← get).fixedAt c.ctx.sec).find? fun b => b.name == p)
  | none => pure none

/-- The type of a sequence of points of the vocabulary's interval (`U`, `V` of a sample). -/
def seqTy : M (Option Ty) := do
  pure (((← get).vocab.intervals.find? (·.sampleExp.isSome)).map fun iv => Ty.fn .real iv.ty)

/-- An inline definition `X\coloneqq e` or `f(y)\coloneqq e` among the binders `bs` of
its context: an argument that is a binder's variable ranges over the binder's
domain, and the binders that `e` uses are implicit parameters, supplied from the
scope at each use. Inside a result or a proof, the definition is local to it. -/
def inlineDef (c : SentCtx) (bs : List BindInfo) (m : MT) : M Nat := do
  match m with
  | .chain lhs [(.defeq, rhs)] =>
    let (hd, args) := match lhs with
      | .app h as => (h, as)
      | _ => (lhs, [])
    let some key := Elab.symKey hd | fail E.unsupported
    -- `F(x_1,x_2)\coloneqq e`: a kernel, a function of the sequence `x`
    let seqArg : Option (Codes × Ty) ← match Elab.kernelPattern args, ← seqTy with
      | some x, some t => pure (some (x, t))
      | _, _ => pure none
    let args := match seqArg with
      | some (x, _) => [MT.id x]
      | none => args
    let argNames ← args.mapM fun a => match a with | .id n => pure n | _ => fail E.unsupported
    let st ← get
    let ids := freeIds 64 argNames rhs
    let used := ids ++ implicitVars st (ids ++ subKeys 64 rhs) ++ lawIds st [rhs] ids
    -- A variable whose domain uses the variables before it (`x\in[0,n]`) needs them all,
    -- in their order: the definition takes them too, so that the domain is a condition on
    -- its own parameters.
    -- (a domain names its own variable by `loc 0` and the variables before it by the
    -- locals above: `Let $a$ and $c$ be real numbers with $c>0$` does not use `a`)
    let dependent (b : BindInfo) : Bool := b.pred.any fun p => shift 1 1 p != p
    let lastDep := ((bs.zipIdx.filter fun (b, _) =>
      (used.contains b.name || argNames.contains b.name) && dependent b).map (·.2)).getLast?
    let imp := (bs.zipIdx.filter fun (b, i) =>
      !argNames.contains b.name && (used.contains b.name || lastDep.any (i < ·))).map (·.1)
    let argInfo : List BindInfo := argNames.map fun n => match bs.find? (·.name == n) with
      | some b => b
      | none => match seqArg with
        | some (x, t) => if x == n then ⟨n, t, none⟩ else ⟨n, .real, none⟩
        | none => ⟨n, .real, none⟩
    let all := imp ++ argInfo
    match lastDep with
    | some l =>
      if (all.take (l + 1)).map (·.name) != (bs.take (l + 1)).map (·.name) then
        fail E.finding (w!"the domain of a variable of this definition depends on a variable before it, and the arguments of " ++ key ++ w!" are not in that order: define it without arguments (Set $" ++ key ++ w!"\\coloneqq …$), or state the variables with it")
    | none => pure ()
    let (v, vty) ← term F (scopeOf all) none rhs
    -- (an argument that no binder introduces has its natural domain)
    let argInfo : List BindInfo :=
      let nat := naturalPreds (argInfo.map fun b => (b.ty, if (bs.any (·.name == b.name)) then some (b.pred.getD (.lam b.ty .tt .tt)) else b.pred)) v
      (argInfo.zip nat).map fun (b, (_, p)) => if bs.any (·.name == b.name) then b else { b with pred := p }
    let all := imp ++ argInfo
    let value := all.foldr (fun b acc => Tm.lam b.ty (holdsAt b.pred (.loc 0)) acc) v
    let ty := all.foldr (fun b acc => Ty.fn b.ty acc) vty
    let i ← addGlob ⟨key, ty, all.map (·.pred), false, 1⟩ value
    -- (a type that the result binds is no parameter: the definition is about it, `Elab.stripKinds`)
    let imp := Elab.dropKinds imp
    let all := Elab.dropKinds all
    if !imp.isEmpty then modify fun st => { st with implicits := st.implicits ++ [(i, imp.map (·.name))] }
    if !all.isEmpty then modify fun st => { st with telescopes := st.telescopes ++ [(i, all)] }
    if localDef c then modify fun st => { st with locals := st.locals ++ [(i, c.ctx.env)] }
    pure i
  | _ => fail E.unsupported


/-- `Set $d_0\coloneqq e$.`: constants, with the claims of the rest of each chain;
under a binder, families and functions of the binder's variable (`setDef`). -/
def constDefs (c : SentCtx) (b : Option BindInfo) (defs : List MT) (labels : List Codes) :
    M (List Nat × List Nat) := do
  let mut ds : List Nat := []
  let mut cs : List Nat := []
  for m in defs do
    match b with
    | some bi =>
      let (d', c') ← setDef c bi m
      ds := ds ++ d'
      cs := cs ++ c'
    | none =>
      match ← fixedFor c m with
      | some fb => do
        let (d', c') ← setDef c fb m
        ds := ds ++ d'
        cs := cs ++ c'
      | none =>
      -- a definition that uses variables of the result or proof (of the section, in the
      -- running text) takes them as implicit parameters
      let st ← get
      let scope : List BindInfo := match c.ctx.kind with
        | .text => (st.fixedAt c.ctx.sec)
        | _ => st.envBinders
      let usesScope := match m with
        | .chain _ [(.defeq, rhs)] =>
          let ids := freeIds 64 [] rhs
          (ids ++ implicitVars st (ids ++ subKeys 64 rhs)).any fun n => scope.any (·.name == n)
        | _ => false
      if usesScope then
        let i ← inlineDef c scope m
        ds := ds ++ [i]
      else
      match m with
      -- `Define $f(x,y)\coloneqq e$.` without a binder: a function of real variables
      | .chain (.app h args) [(.defeq, _)] => do
        if (symKey h).isNone || (!args.all (fun a => match a with | .id _ => true | _ => false) && (Elab.kernelPattern args).isNone) then
          fail E.finding w!"the left side of a definition is a symbol ($X$, $d_0$) or a function of variables ($f(x,y)$)"
        let i ← inlineDef c [] m
        ds := ds ++ [i]
      | .chain lhs ((.defeq, rhs) :: more) => do
        let some key := symKey lhs
          | fail E.finding w!"the left side of a definition is a symbol ($X$, $d_0$) or a function of variables ($f(x,y)$); for a family ($A_{ij}$), say what its indices range over (For $i,j\\in\\{1,2\\}$, set …)"
        let (v, vty) ← term F [] none rhs
        let i ← addGlob ⟨key, vty, [], false, 1⟩ v
        let x : Tm × Ty := (.glob i, vty)
        let ps ← more.mapM fun (r, y) => do
          if r == .mem then Elab.term.member F [] x y
          else do relTm r x (← term F [] none y)
        let ids ← ps.mapM fun p => emit c p []
        ds := ds ++ [i]
        cs := cs ++ ids
      | _ => fail E.unsupported
  addLabels labels cs true
  pure (ds, cs)

/-- `For $u,v\in A$, set $f(u,v)\coloneqq e$, …`: functions of all the binder's
variables, in their order. Under `u,v\in[0,1]`, `M(u,v)\coloneqq\min\{u,v\}` is a
function on the unit square, like a copula. -/
def multiDefs (bs0 : List BindInfo) (defs : List MT) (labels : List Codes) (imp : List BindInfo := []) :
    M (List Nat × List Nat) := do
  let mut ds : List Nat := []
  -- (`For $t\in[0,1]$ and $u,v\in[0,1]$, let $f_t(v)\coloneqq …$ and $Q_t(u,v)\coloneqq …$`:
  -- a definition takes the variables of the binder that its arguments name, in the
  -- binder's order; a variable it leaves out has no condition)
  let pick (names : List Codes) : List BindInfo :=
    let kept := bs0.filter fun b => names.contains b.name
    let dropped := bs0.filter fun b => !names.contains b.name
    let laterKept := (bs0.dropWhile fun b => names.contains b.name).filter fun b => names.contains b.name
    if kept.map (·.name) == names && dropped.all (·.pred.isNone) && laterKept.all (·.pred.isNone) then kept else bs0
  for m in defs do
    let bs : List BindInfo := match m with
      | .chain (.app h args) [(.defeq, _)] =>
        let names := args.filterMap fun a => match a with | .id n => some n | _ => none
        match familyKey h with
        | some (_, p) => if bs0.head?.map (·.name) == some p then pick (p :: names) else pick names
        | none => pick names
      | _ => bs0
    match m with
    -- `For $r\in[0,1]$ and $g\in[-r,r]$, set $C_{r,g}\coloneqq e$`: a family with the
    -- binder's variables, all of them and in their order, as its subscripts
    | .chain (.sub (.id k) (.tuple idx)) [(.defeq, rhs)] =>
      let names ← idx.mapM fun a => match a with | .id n => pure n | _ => fail E.unsupported
      if names != bs.map (·.name) then
        fail E.finding (w!"the subscripts of the family " ++ k ++ w!" are the variables of the binder before it, all of them and in its order (For $r\\in[0,1]$ and $g\\in[-r,r]$, set $C_{r,g}\\coloneqq …$)")
      let all := imp ++ bs
      let (i, _) ← recDef { key := k, ty := .real, doms := [], family := true, indices := names.length } all rhs
      if !(Elab.dropKinds imp).isEmpty then modify fun st => { st with implicits := st.implicits ++ [(i, (Elab.dropKinds imp).map (·.name))] }
      ds := ds ++ [i]
    -- `For every integer $n\ge1$ and every real number $c>0$, set $P_{n,c}(x)\coloneqq e$`: a
    -- family with the first variables of the binder as its subscripts, of functions of the
    -- others, or else of real variables with their natural domains
    | .chain (.app (.sub (.id k) (.tuple idx)) args) [(.defeq, rhs)] =>
      let names ← idx.mapM fun a => match a with | .id n => pure n | _ => fail E.unsupported
      let argNames ← args.mapM fun a => match a with | .id n => pure n | _ => fail E.unsupported
      let subs := bs.take names.length
      let rest := bs.drop names.length
      if names != subs.map (·.name) then
        fail E.finding (w!"the subscripts of the family " ++ k ++ w!" are the first variables of the binder before it, in its order (For $r\\in[0,1]$ and $s>0$, set $f_{r,s}(x)\\coloneqq …$)")
      let i ← if rest.isEmpty then do
          if argNames.any names.contains || argNames.eraseDups.length != argNames.length then fail E.unsupported
          let ats := argNames.map fun _ => Ty.real
          let front := imp ++ subs
          let (v, vty) ← term F ((argNames.zip ats).reverse ++ scopeOf front) none rhs
          let argDoms := naturalPreds (ats.map (·, none)) v
          let value := front.foldr (fun b t => Tm.lam b.ty (holdsAt b.pred (.loc 0)) t) (lamWrapD argDoms v)
          addGlob ⟨k, front.foldr (fun b t => Ty.fn b.ty t) (tyWrap ats vty), front.map (·.pred) ++ argDoms.map (·.2), true, names.length⟩ value
        else do
          if argNames != rest.map (·.name) then fail E.unsupported
          pure (← recDef { key := k, ty := .real, doms := [], family := true, indices := names.length } (imp ++ bs) rhs).1
      if !(Elab.dropKinds imp).isEmpty then modify fun st => { st with implicits := st.implicits ++ [(i, (Elab.dropKinds imp).map (·.name))] }
      ds := ds ++ [i]
    -- `For $s\in[0,1]$ and $u,v\in[0,1]$, set $S_s(u,v)\coloneqq e$`: a family, indexed by
    -- the first variable, of functions of the others. Inside a result or a proof, the
    -- variables of the result it uses (`imp`) are implicit parameters
    | .chain (.app h args) [(.defeq, rhs)] =>
      if let some (k, p) := familyKey h then
        if bs.head?.map (·.name) == some p then
          let names ← args.mapM fun a => match a with | .id n => pure n | _ => fail E.unsupported
          if names != (bs.drop 1).map (·.name) then fail E.unsupported
          let all := imp ++ bs
          let (i, _) ← recDef ⟨k, .real, [], true, 1⟩ all rhs
          if !(Elab.dropKinds imp).isEmpty then modify fun st => { st with implicits := st.implicits ++ [(i, (Elab.dropKinds imp).map (·.name))] }
          ds := ds ++ [i]
          continue
      let names ← args.mapM fun a => match a with | .id n => pure n | _ => fail E.unsupported
      if names != bs.map (·.name) then fail E.unsupported
      let some key := Elab.symKey h | fail E.unsupported
      let all := imp ++ bs
      let (i, _) ← recDef ⟨key, .real, [], false, 1⟩ all rhs
      if !(Elab.dropKinds imp).isEmpty then modify fun st => { st with implicits := st.implicits ++ [(i, (Elab.dropKinds imp).map (·.name))] }
      modify fun st => { st with params := st.params ++ [(i, names)] }
      ds := ds ++ [i]
    | _ => fail E.unsupported
  addLabels labels [] true
  pure (ds, [])

/-- `define continuous functions $f,g:A\to\R$ by $f(a)=c$, …, and DISPLAY` with
`f'(x) = …` in the display: `f(x) = c + ∫_a^x f'(t)\,dt` for `x ∈ A` (defined when the
derivative is integrable between `a` and `x`). Where no piece of a piecewise
derivative applies (at finitely many points), the integrand is `0`, which does not
change the integral. Under a binder `p`, `f_p` is a family. -/
def defDeriv (bi : Option BindInfo) (names : List MT) (dom cod : MT) (anchors : List MT)
    (derivs : MT) (labels : List Codes) : M (List Nat × List Nat) := do
  let (aty, apred) ← domainOf true dom
  let (cty, _) ← domainOf true cod
  if aty != .real || cty != .real then fail E.unsupported
  let rows := match derivs with | .conj xs => xs | m => [m]
  let sc0 : Scope := match bi with | some b => [(b.name, b.ty)] | none => []
  let mut ids : List Nat := []
  for n in names do
    let some nk := Elab.symKey n | fail E.unsupported
    let (key, family) ← match n, bi with
      | .sub (.id k) (.id p), some b => if p == b.name then pure (k, true) else fail E.unsupported
      | .id k, none => pure (k, false)
      | _, _ => fail E.unsupported
    -- the value at one point
    let some (a, cv) := anchors.findSome? (fun an => match an with
        | .chain (.app h [a]) [(.eq, cv)] => if Elab.symKey h == some nk then some (a, cv) else none
        | _ => none)
      | fail E.referent nk
    -- the derivative
    let some (x, g) := rows.findSome? (fun r => match r with
        | .chain (.app (.sup h (.id d)) [.id x]) [(.eq, g)] =>
          if d == [39] && Elab.symKey h == some nk then some (x, g) else none
        | _ => none)
      | fail E.referent nk
    let at_ ← asReal (← term F sc0 none a)
    let ct ← asReal (← term F sc0 none cv)
    let gt ← asReal (← term F ((x, .real) :: (w!"", .real) :: sc0) none g)
    let gl := Tm.lam .real .tt (zeroElsewhere gt)
    let a1 := shift 1 0 at_
    let integral := Tm.app (.app (.app (.prim .intervalIntegral) a1) (.loc 0)) gl
    let integrable := Tm.app (.app (.app (.prim .intervalIntegrable) gl) a1) (.loc 0)
    let body := Tm.add (shift 1 0 ct) (.guard integrable integral)
    let fx := Tm.lam .real (holdsAt apred (.loc 0)) body
    let (g, v) : Glob × Tm := match bi with
      | some b => (⟨key, .fn b.ty (.fn .real .real), [b.pred, apred], family, 1⟩, Tm.lam b.ty (holdsAt b.pred (.loc 0)) fx)
      | none => (⟨key, .fn .real .real, [apred], family, 1⟩, fx)
    let i ← addGlob g v
    ids := ids ++ [i]
  addLabels labels [] true
  pure (ids.eraseDups, [])

/-- `For B, let $X_p$ denote NP`. -/
def letDenote (b : BindInfo) (sym : MT) (np : List Chunk) : M (List Nat × List Nat) := do
  let (key, family) ← match sym with
    | .sub (.id k) (.id p) => if p == b.name then pure (k, true) else
        fail E.finding (w!"a family defined under a binder carries the binder's variable " ++ b.name ++ w!" as its subscript ($D_c$ for every $c$)")
    -- `\gamma^T`: a family written with a superscript
    | .sup (.id k) (.id p) => if p == b.name then pure (k ++ w!"^", true) else
        fail E.finding (w!"a family defined under a binder carries the binder's variable " ++ b.name ++ w!" as its subscript ($D_c$ for every $c$)")
    | .id k => pure (k, false)
    | _ => fail E.finding w!"the symbol a sentence defines is a name ($X$, $d_0$, $\\Gamma$) or a function of variables ($f(x,y)$)"
  let sc : Scope := [(b.name, b.ty)]
  let (val, vty) ← match np with
    -- the law of $(X, f(X))$ for $X$ uniformly distributed on $[0,1]$
    -- (the interval is a type of the article's vocabulary, with its Lebesgue measure)
    | [.w t, .w l, .w o, .m pair, .w fr, .m [.id x], .w u, .w d, .w on, .m zo] =>
      let iv? ← match Math.parseFormula zo with
        | some zm => Elab.intervalType zm
        | none => pure none
      match iv? with
      | none => fail E.noun
      | some iv =>
      if [t, l, o, fr, u, d, on] == [w!"the", w!"law", w!"of", w!"for", w!"uniformly", w!"distributed", w!"on"] then do
        match Math.parseFormula pair with
        | some (.tuple [e1, e2]) => do
          -- λ A. Leb {x : A(e1(x), e2(x))}, with A a measurable subset of the square
          let set2 : Ty := .fn iv.ty (.fn iv.ty .prop)
          let sc' := (x, iv.ty) :: (w!"", set2) :: sc
          let t1 ← term F sc' none e1
          let t2 ← term F sc' none e2
          let a1 ← coerce t1.1 t1.2 iv.ty
          let a2 ← coerce t2.1 t2.2 iv.ty
          let set := Tm.lam iv.ty .tt (.app (.app (.loc 1) a1) a2)
          let body := Tm.guard (.app (.const iv.measurable1) set) (.app (.const iv.lebesgue) set)
          pure (Tm.lam set2 (.app (.const iv.measurable2) (.loc 0)) body, .fn set2 .real)
        | _ => fail E.unsupported
      else fail E.noun
    | .w t :: rest =>
      if t != w!"the" then fail E.unsupported
      else do
        -- `the set of positive definite $d\times d$ matrices`: the objects that the plural noun
        -- phrase describes, for each value of the binder's variable
        let members : Option (List Chunk) := match rest with
          | .w s :: .w o :: more =>
            if [w!"set", w!"class", w!"family", w!"collection"].contains s && o == w!"of" && !more.isEmpty then some more else none
          | _ => none
        let st0 ← get
        let asSet : Option (Tm × Ty) ← match members with
          | some more =>
            tryCatch (do
                let o ← nounPhrase more sc
                if !o.name.isEmpty then pure none else
                pure (some (Tm.lam o.ty .tt (holdsAt o.pred (.loc 0)), Ty.fn o.ty .prop))) fun _ => do set st0; pure none
          | none => pure none
        if let some r := asSet then pure r else
        let ws := wordsOf rest
        -- a notion of the vocabulary with its arguments (`the copula associated with
        -- $\gamma_{T_w}$`)
        let vocabNotion : M (Tm × Ty) := do
          let V := (← get).vocab
          let cands := V.notions.filterMap fun n => (Notation.matchSlots n.name rest []).map fun a => ((n, a), [])
          let elabArgs (args : List (List MTok)) : M (List (Tm × Ty)) := args.mapM fun a => do
            let some m := Math.parseFormula a | fail E.unsupported
            term F sc none m
          let fits (na : Notion × List (List MTok)) : M Unit := do
            let _ ← applyAll na.1.value na.1.ty na.1.doms (← elabArgs na.2)
          match ← theMeaningBy (fun (na : Notion × List (List MTok)) => (na.1.ty, na.1.value)) (·.1.field) fits rest cands with
          | some ((n, args), _) =>
            let ts ← elabArgs args
            applyAll n.value n.ty n.doms ts
          | none => fail E.noun ((ws.intersperse [32]).flatten)
        match mathsOf rest with
        | [arg] => do
          match lookupWords (← get).ops ws with
          | some i =>
            let g := ((← get).globs[i]?).getD default
            let m ← liftO (Math.parseFormula arg) E.unsupported
            let a ← term F sc none m
            applyAll (.glob i) g.ty g.doms [a]
          | none => vocabNotion
        | _ => vocabNotion
    | _ => fail E.unsupported
  let value := Tm.lam b.ty (holdsAt b.pred (.loc 0)) val
  let i ← addGlob ⟨key, .fn b.ty vty, [b.pred], family, 1⟩ value
  pure ([i], [])

/-- `Let DISPLAY denote the NAME, NAME, and NAME NOUNS.`, `Let $f(x)\coloneqq e$ denote the
NAME NOUN.`: each definition, named by one of the names (words that are not read), of an
object of the noun. The variables of a definition `f(x,y)\coloneqq e` range over the
arguments of the noun's objects, in order (with the field `unitsquare`, the points of
`[0,1]` for a copula), and that `f` is such an object is a claim of the sentence. The
noun is the longest end of the last name that is a noun of the article or of its
vocabulary and leaves a name before it. -/
def defsNamed (c : SentCtx) (defs : List MT) (labels : List Codes) (np : List Chunk) :
    M (List Nat × List Nat) := do
  -- the names, separated by `,` and `and`
  let rec split : List Chunk → List Chunk → List (List Chunk) → List (List Chunk)
    | [], cur, acc => (cur.reverse :: acc).reverse
    | ch :: rest, cur, acc =>
      match ch with
      | .p 44 => split rest [] (cur.reverse :: acc)
      | .w w => if w == w!"and" then split rest [] (cur.reverse :: acc) else split rest (ch :: cur) acc
      | _ => split rest (ch :: cur) acc
  let items := (split np [] []).filter (!·.isEmpty)
  if items.length != defs.length then
    fail E.finding w!"after `denote the`, a name for each definition, in their order, and the noun after the last name (the comonotonicity and independence copulas)"
  let last := items.getLast?.getD []
  let st0 ← get
  let mut found : Option BindInfo := none
  for l in ((List.range last.length).filter (· ≥ 1)).reverse do
    if found.isNone then
      found ← tryCatch (some <$> nounPhrase (last.drop (last.length - l))) fun _ => do
        set st0
        pure none
  let some bi := found | fail E.noun (((wordsOf last).intersperse [32]).flatten)
  let mut ds : List Nat := []
  let mut cs : List Nat := []
  for m in defs do
    let ids ← match m with
      | .chain (.app _ args) [(.defeq, _)] => do
        let names ← args.mapM fun a => match a with | .id n => pure n | _ => fail E.unsupported
        let tys := argTypes bi.ty names.length
        if tys.length != names.length then fail E.type
        let bis : List BindInfo := (names.zip tys).map fun (n, t) => ⟨n, t, none⟩
        pure (← multiDefs bis [m] [] []).1
      | _ => pure (← constDefs c none [m] []).1
    for i in ids do
      let g := ((← get).globs[i]?).getD default
      if g.ty != bi.ty then fail E.type
      if let some p := bi.pred then
        let id ← emit c (.app p (.glob i)) []
        cs := cs ++ [id]
    ds := ds ++ ids
  addLabels labels [] true
  pure (ds, cs)

/-- `We say that a N $x$ is PHRASE of a M $y$ if φ for all u,v∈A`. -/
def weSay (subj : List Chunk) (phrase : List Codes) (o : List Chunk) (cond : MT) (vs : List Codes) (d : MT) :
    M (List Nat × List Nat) := do
  let s ← nounPhrase subj
  let t ← nounPhrase o
  let bs ← binderInfos (.every vs d)
  let sc := scopeOf ([s, t] ++ bs)
  let body ← prop sc none cond
  let inner := forallBinders (bs.map fun b => (b.name, b.ty, b.pred.map fun p => Tm.app p (.loc 0))) body
  let value := Tm.lam s.ty (holdsAt s.pred (.loc 0)) (.lam t.ty (holdsAt t.pred (.loc 0)) inner)
  let i ← addGlob ⟨[], .fn s.ty (.fn t.ty .prop), [s.pred, t.pred], false, 1⟩ value
  modify fun st => { st with preds := st.preds ++ [(phrase, i)] }
  pure ([i], [])

/-- `let $S$ denote the class of Ns, that is, NP`: `S` is the class described by
the noun phrase `NP`, and `N` (singular) names it. -/
def defClass (sym : MT) (plural : List Codes) (np : List Chunk) : M (List Nat × List Nat) := do
  let key ← match sym with | .id k => pure k | _ => fail E.unsupported
  -- without `that is, NP`, the class is a noun of the vocabulary
  modify fun st => { st with strongConds := plural.isEmpty }
  let st0 ← get
  -- (a gloss that is not read, `that is, distribution functions on $[0,1]^2$ with uniform
  -- marginals, and we refer to …`, when the class itself is a noun of the vocabulary: the
  -- noun is the definition)
  let b ← tryCatch (nounPhrase (if np.isEmpty then plural.map Chunk.w else np)) fun e => do
    if np.isEmpty || plural.isEmpty then throw e
    set { st0 with strongConds := false }
    tryCatch (nounPhrase (plural.map Chunk.w)) fun _ => throw e
  modify fun st => { st with strongConds := false }
  -- (a noun phrase with a variable describes the members: `the class of functions
  -- $f:[0,1]\to\mathbb{R}$ with $φ$`; the class then has its symbol only)
  -- (`the set of couplings, that is, probability measures $\gamma$ on $[0,1]^2$ with …`: a
  -- gloss with a variable, for a class that is a noun of the vocabulary)
  let b ← if !b.name.isEmpty && !plural.isEmpty then
      tryCatch (do set st0; nounPhrase (plural.map Chunk.w)) fun _ => fail E.unsupported b.name
    else pure b
  if !b.name.isEmpty && !plural.isEmpty then fail E.unsupported b.name
  let p := b.pred.getD (.lam b.ty .tt .tt)
  let i ← addGlob ⟨key, .fn b.ty .prop, [none], false, 1⟩ p
  if plural.isEmpty then return ([i], [])
  let sing := plural.dropLast ++ (plural.getLast?.map singular).toList
  let names := [sing, (sing.getLast?).toList].eraseDups
  modify fun st => { st with nouns := st.nouns ++ names.map (·, i), classes := st.classes ++ [(plural, i)] }
  pure ([i], [])

/-! ## Inline definitions and notions -/

/-- The variables a noun phrase binds: the variables of its formulas (`$m$`, `$1\le m\le n$`). -/
def npVars (np : List Chunk) : List Codes :=
  (mathsOf np).flatMap fun ts => match varName ts with
    | some v => [v]
    | none => ((Grammar.binderMath ts).map (·.1)).getD []

/-- Whether `f` holds of the chunks from some place on. -/
def anyTail (f : List Chunk → Bool) : List Chunk → Bool
  | [] => false
  | c :: cs => f (c :: cs) || anyTail f cs

/-- The places, from `k` on, of the words of which `f` holds and after which a formula stands; not
the place 0. -/
def wordsBeforeMath (f : Codes → Bool) : Nat → List Chunk → List Nat
  | _, [] => []
  | k, c :: cs =>
    match c, cs with
    | .w p, .m _ :: _ => if k > 0 && f p then k :: wordsBeforeMath f (k + 1) cs else wordsBeforeMath f (k + 1) cs
    | _, _ => wordsBeforeMath f (k + 1) cs

/-- A noun phrase without the formulas that are values of the variables of its modifiers
(`$n$` in `a graph $G$ on $n$ vertices`): those are not variables that it binds. -/
def withoutSlotArgs (V : Vocab) (np : List Chunk) : List Chunk := Id.run do
  -- (`@the midpoint of $A$ and $B$ $M$`: the variable is the last formula)
  if (match np.head? with | some (.w w) => w == w!"@the" | _ => false) then
    return (match np.getLast? with | some c => [c] | none => [])
  -- (with the modifiers of the nouns of types, `a group $G$ of order $n$`)
  -- (each list is filtered by itself: the kernel keeps what it computed of a list of the
  -- vocabulary for the next call, and of an appended list it does not)
  let mods : List (List Modifier) := [Generic.slotsOf V.mods, V.generic.kindSlots, V.generic.slots]
  -- (the object a noun's complement names, `subgroup of $G$`, `a vector space $V$ over $K$`)
  let preps : List Codes := Generic.prepsOf V.nouns ++ V.generic.kindPreps ++ V.generic.nounPreps ++
    -- (and the last word of a second complement, `… indexed by $I$`)
    (Generic.lastsOf V.nouns ++ V.generic.nounLasts)
  -- (the two types of the maps of a set or family of maps, `a set of maps $F$ from $X$ to $Y$`:
  -- types that the article has bound, which the phrase uses; were they counted as its own
  -- variables, the binder would come before the types of the result that it is about)
  let ofMaps : Bool := anyTail (fun cs => match cs with
    -- (and of a sequence of maps, `a sequence of maps $(f_n)$ from $X$ to $Y$`)
    | .w a :: .w b :: .w c :: _ => (a == w!"set" || a == w!"sequence") && b == w!"of" && (c == w!"maps" || c == w!"functions")
    | _ => false) np
  -- (and the three types of a function of maps, `a functional of maps $G$ from $X$ to $Y$ with
  -- values in $Z$`)
  let ofFunc : Bool := anyTail (fun cs => match cs with
    | .w a :: .w b :: .w c :: _ => a == w!"functional" && b == w!"of" && c == w!"maps"
    | _ => false) np
  let argIdx : List Nat := wordsBeforeMath (fun p => preps.contains (Grammar.lower p) ||
      (ofMaps && (Grammar.lower p == w!"from" || Grammar.lower p == w!"to")) ||
      (ofFunc && (Grammar.lower p == w!"from" || Grammar.lower p == w!"to" || Grammar.lower p == w!"in"))) 0 np
  if mods.all List.isEmpty && argIdx.isEmpty then return np
  -- (the modifiers that begin with a word start at no formula, and those that begin with no word
  -- of the phrase at no word: a set of words is a number, a bit for their first two letters, so
  -- that a modifier is looked at once and not at every place)
  let bit (w : Codes) : Nat := match w with
    | a :: b :: _ => Nat.add (Nat.mul 128 (Nat.land a 127)) (Nat.land b 127)
    | [a] => Nat.land a 127
    | [] => 0
  let words : Nat := np.foldl (fun s c => match c with | .w w => Bits.add s (bit w) | _ => s) 0
  let here : List (List Modifier) := mods.map (·.filter fun m => match m.phrase with
    | .w w :: _ => Bits.has words (bit w) | _ => true)
  let noWord : List (List Modifier) := mods.map (·.filter fun m => match m.phrase with | .w _ :: _ => false | _ => true)
  let drop : List Nat := argIdx.map (· + 1) ++ (List.range np.length).flatMap fun k =>
    let suffix := np.drop k
    let at_ := match suffix with | .m _ :: _ => noWord | .w _ :: _ => here | _ => mods
    (at_.flatMap fun ms => ms.filterMap fun m => match Notation.startsApart m.phrase suffix with
      | true => none
      | false => (Notation.matchPrefixGo m.phrase suffix []).map fun (_, rest) =>
          (List.range (suffix.length - rest.length)).map (k + ·)).flatten
  pure ((np.zipIdx.filter fun (c, i) => match c with | .m _ => !drop.contains i | _ => true).map (·.1))

/-- The variables a binder binds, as its words name them; a condition `If $φ$` binds the
free variables of `φ` other than those of `env` (the variables of the result) and the
terms of sequences. -/
def bindNames1 (st : St) (env : List Codes) : Bind → List Codes
  -- (`Suppose that $x_1>0$.` after a sequence `x` of the scope: its term, no new variable)
  | .every vs _ => vs.map fun v =>
    let bs := st.envBinders ++ st.fixed.map (·.2)
    ((bs.find? fun b =>
      (match b.ty with | .fn .real t => t == .real || Elab.isBase t | _ => false) &&
      v.length > b.name.length + 1 && v.take (b.name.length + 1) == b.name ++ [95] &&
      (v.drop (b.name.length + 1)).all fun c => 48 ≤ c && c ≤ 57).map (·.name)).getD v
  | .noun np => (mathsOf (withoutSlotArgs st.vocab np)).flatMap fun ts =>
    match (Grammar.seqBound ts).bind fun (l, _) => Grammar.seqVars l with
    | some (x, _, _, _) => [x]
    | none => npVars [.m ts]
  | .ifCond φ =>
    let free := ((dropBoundIndices st φ (freeIds 64 [] φ)).filter fun n => !(st.globs.zipIdx.any fun (g, i) => g.key == n && !g.family && Elab.visibleIn st i) && !constName n && !st.vocab.symbols.any (·.sym == n) && !st.vocab.methods.any (·.op == .fn n)).eraseDups
    (seqFree st [] φ free).filter (!env.contains ·)
  | .hyp b => bindNames1 st env b
  | _ => []

def bindNames (st : St) (env : List Codes) (bs : List Bind) : List Codes :=
  bs.flatMap fun b => match b with
    | .many bs => bs.flatMap (bindNames1 st env)
    | .hyp (.many bs) => bs.flatMap (bindNames1 st env)
    | b => bindNames1 st env b

/-- The formulas of a binder's domain and conditions (the ends of a sequence's indices). -/
def bindMaths1 : Bind → List MT
  | .every _ d => [d]
  | .noun np => (mathsOf np).flatMap fun ts =>
    match (Grammar.seqBound ts).bind fun (l, b) => (Grammar.seqVars l).map (·, b) with
    | some ((_, name, lo, hi), bound) => [lo, hi] ++ (Math.parseFormula (name ++ bound)).toList
    -- (a signature, `f\colon A\to B`, whose sets may be variables of the result)
    | none => ((Math.parseFormula ts) <|> (Math.parseSig ts)).toList
  | .ifCond φ => [φ]
  | .hyp b => bindMaths1 b
  | _ => []

def bindMaths (bs : List Bind) : List MT :=
  bs.flatMap fun b => match b with
    | .many bs => bs.flatMap bindMaths1
    | .hyp (.many bs) => bs.flatMap bindMaths1
    | b => bindMaths1 b

/-- Make the definitions of a clause: those after it (`where`) and those inside a
comparison (`the geometric mean $G\coloneqq\sqrt{ab}$`), which become their symbols. -/
def inlineClause (c : SentCtx) (bs : List BindInfo) (defs : List MT) (k : Clause) : M Clause := do
  -- (a definition of the sentence names a new symbol: `…, where $x=1$` of a bound `x` would
  -- leave the clause about the variable, and the definition unused)
  let st ← get
  for d in defs do
    let key : Option Codes := match d with
      | .chain (.app h _) _ | .chain h _ => Elab.symKey h
      | _ => none
    if let some key := key then
      if (bs ++ st.envBinders ++ st.fixed.map (·.2)).any (·.name == key) then
        fail E.finding (w!"$" ++ key ++ w!"$ is a variable here, and the definition in this sentence would name it again: define a new letter, or state the equation as a hypothesis (Suppose that …)")
  for d in defs do discard <| inlineDef c bs d
  let side (m : MT) : M MT := match m with
    | .chain lhs [(.defeq, _)] => do discard <| inlineDef c bs m; pure lhs
    | _ => pure m
  match k with
  | .compare l r rr => pure (.compare (← side l) r (← side rr))
  | _ => pure k

/-- `x\mapsto e` (with its domain, `x\mapsto e,\ x\in D`) is non-increasing, …:
`∀ s t ∈ D, s ≤ t → e(t) ≤ e(s)`. -/
def monoTm (sc : Scope) (m : MT) (mono : Mono) : M Tm := do
  let (x, e, dom) ← match m with
    | .mapsto (.id x) e => pure (x, e, none)
    | .conj [.mapsto (.id x) e, .chain (.id y) [(.mem, d)]] =>
      if x == y then pure (x, e, some d) else fail E.unsupported
    | _ => fail E.unsupported
  let (ty, p) ← match dom with
    | some d => domainOf true d
    | none => pure (.real, none)
  if ty != .real then fail E.unsupported
  let et ← asReal (← term F ((x, ty) :: (w!"", ty) :: sc) none e)
  let es ← asReal (← term F ((w!"", ty) :: (x, ty) :: sc) none e)
  let (pre, concl) : Tm × Tm := match mono with
    | .nonincreasing => (.le (.loc 1) (.loc 0), .le et es)
    | .nondecreasing => (.le (.loc 1) (.loc 0), .le es et)
    | .increasing => (.lt (.loc 1) (.loc 0), .lt es et)
    | .decreasing => (.lt (.loc 1) (.loc 0), .lt et es)
  pure (.all ty (.imp (holdsAt p (.loc 0)) (.all ty (.imp (holdsAt p (.loc 0)) (.imp pre concl)))))

/-- The condition of a notion, about its subject (`loc 0` of `sc`). -/
def notionBody (sc : Scope) (cond : NotionCond) : M Tm := do
  -- (the binders' domains may use the subject: `for every $g\in G$`)
  let before : List BindInfo := sc.reverse.map fun (n, t) => ⟨n, t, none⟩
  match cond with
  | .formula f binds =>
    let bs := (← bindersInfos binds before)
    pure (wrap bs (← prop (scopeOf bs ++ sc) none f))
  | .mono binds m mono =>
    let bs := (← bindersInfos binds before)
    pure (wrap bs (← monoTm (scopeOf bs ++ sc) m mono))
  | .clause _ => fail E.unsupported

/-- A notion of types that the article defines (`A ring $R$ is called reduced if …`, `Let
$R$ be a ring. We say that $R$ is reduced if …`): the definition `i` is a statement about
the type of its subject `s`, with the classes that the type was bound with, and from here
on a word of this article for every type with these structures: `a reduced ring $S$`, `$K$
is reduced` for a field `K`. After `is called a`, it is a noun of types that has the
classes of the subject's noun (`A ring $R$ is called a domain if …`: `Let $D$ be a
domain`). -/
def addKindNotion (i : Nat) (s : BindInfo) (names : List (List Codes)) (noun : Bool) : M Unit := do
  let .kind n := s.ty | pure ()
  let st ← get
  -- (a statement about this type alone)
  if !(((Tm.defTvars st.values).getD i []).all (· == n)) then return
  let regs ← Elab.classesOf n
  let at_ : Tm := .globAt i [(n, .par 0)]
  let asked : List Tm := match s.pred with
    | some (.lam (.kind _) .tt body) => body.conjuncts.filterMap fun c => match c with
      | .inst c => some (Tm.inst (c.substTvars [(n, .par 0)]))
      | _ => none
    | _ => []
  let G : Generic := names.foldl (fun (G : Generic) name =>
    let words : Phrase := name.map PItem.w
    let plural : Phrase := (name.dropLast ++ (name.getLast?.map (· ++ [115])).toList).map PItem.w
    let kindNoun : Noun :=
      { sing := words, plural := plural, ty := .kind 0, pred := .lam (.kind 0) .tt (Elab.conjAll (asked ++ [at_])),
        field := w!"this article", doc := "a notion of types that the article defines" }
    let kindMod : Modifier :=
      { phrase := words, prenominal := true, ty := .kind 0, pred := .lam (.kind 0) .tt at_,
        field := w!"this article", doc := "a notion of types that the article defines" }
    -- (`a nontrivial group`: not `trivial`)
    let nonMod : List Modifier := match name with
      | [w] => [{ kindMod with phrase := [PItem.w (w!"non" ++ w)], pred := .lam (.kind 0) .tt (.not at_) }]
      | _ => []
    if noun && !name.contains w!"-" then { G with kinds := G.kinds ++ [kindNoun] }
    else { G with kindMods := G.kindMods ++ [kindMod] ++ nonMod }) {}
  modify fun st => { st with vocab := { st.vocab with
    generic := st.vocab.generic.append G, globNeeds := st.vocab.globNeeds ++ [(i, regs)] } }

/-- `We call a copula $C$ NAME (ABBR) if COND.`: the notion `λ C, COND`, named by
`NAME` and `ABBR`. -/
def defNotion (subj : List Chunk) (name abbr : List Codes) (cond : NotionCond)
    (clauseBody : Option (Scope → M Tm) := none) (noun : Bool := false) : M (List Nat × List Nat) := do
  -- (`is called a NAME`: the name of a kind of object, `Let $G$ be a NAME`, `every NAME`)
  let asNoun (i : Nat) : List (List Codes × Nat) :=
    if !noun || name.contains w!"-" then [] else
    [(name, i), (name.dropLast ++ (name.getLast?.map (· ++ [115])).toList, i)]
  let st0 ← get
  -- `Let $G$ be a group. An element $g\in G$ is called NAME if …`: a notion of the objects
  -- of the result's variables (`G`): an object is NAME if it is, for some values of them
  let env := st0.envBinders
  let viaEnv ← match subj with
    | [.m [.id _]] => pure none
    | np =>
      if env.isEmpty then pure none else
      tryCatch (do let _ ← nounPhrase np; set st0; pure none) fun e => do
        set st0
        let outer := scopeOf env
        -- (also where the phrase is read with the variables of the result only, whatever it
        -- fails with without them: `a set $K$ of subsets of $V$`)
        if e.code != E.undefined && e.code != E.free then
          let withEnv ← tryCatch (do let _ ← nounPhrase np outer; pure true) fun _ => pure false
          set st0
          if !withEnv then throw e
        let s ← nounPhrase np outer
        if s.name.isEmpty then fail E.unsupported
        let sc := (s.name, s.ty) :: outer
        let body ← match cond, clauseBody with
          | .clause _, some cb => cb sc
          | _, _ => notionBody sc cond
        let t := Tm.and (holdsAt s.pred (.loc 0)) body
        -- (the object outermost, the variables inside: `λ g, ∃ G, … ∧ t`)
        let n := env.length
        let t' := Tm.subst (.loc n) 0 t
        -- (a type that the result binds is not hidden so: the object is an element of it,
        -- and the notion is one of that type, with what the result asks of the type beyond
        -- its classes, `a finite group $G$`)
        let extras ← env.mapM kindExtra
        -- (a variable of the result that the notion names is a parameter of the notion, the
        -- variable of that name where the word is used; the others are hidden: for some
        -- values of them. A parameter is bound here by the variable of the notion, `uses`
        -- further out: beyond the binders of the variables before it and the object)
        -- (the variables that the condition names: one that only the noun phrase of the
        -- object names, `an element $g\in G$`, is hidden as before)
        let uses := notionUses env (Tm.subst (.loc n) 0 body)
        let params : List BindInfo := (env.zip uses).filterMap fun (b, u) => if u then some b else none
        let m := params.length
        let ex := ((List.range n).zip (env.zip extras)).foldr (fun (kbx : Nat × BindInfo × Tm) acc =>
          let (k, b, x) := kbx
          match b.ty with
          | .kind _ => Tm.subst .tt 0 (Tm.mkAnd x acc)
          | _ =>
            let inner := match b.pred with
              | some q => Tm.and (.app q (.loc 0)) acc
              | none => acc
            if uses.getD k false then
              -- (here the `k` variables before this one are still to be bound, the types
              -- among them too; then the object, then the parameters, the last of them first)
              let no := ((uses.take k).filter id).length
              Tm.app (.lam b.ty .tt inner) (.loc (k + 1 + (m - 1 - no)))
            else Tm.ex b.ty inner) t'
        pure (some (s, ex, params))
  if let some (s, ex, params) := viaEnv then
    let gty : Ty := params.foldr (fun b acc => .fn b.ty acc) (.fn s.ty .prop)
    let i ← addGlob ⟨[], gty, (params.map fun _ => none) ++ [none], false, 1⟩
      (params.foldr (fun b acc => .lam b.ty .tt acc) (.lam s.ty .tt ex))
    if !params.isEmpty then
      modify fun st => { st with implicits := st.implicits ++ [(i, params.map (·.name))] }
      -- (the signature or the complement of the subject, from which a use finds them)
      if let some sh := chunksShape subj then
        modify fun st => { st with notionShapes := st.notionShapes ++ [(i, sh)] }
    let names := [name] ++ (if abbr.isEmpty then [] else [abbr])
    -- (`is called a NAME`: a noun for such objects, which is read as the notion before the
    -- noun of the subject, `a NAME $B$ of $X$`)
    let head : List Codes := (subj.takeWhile fun c => match c with | .w _ => true | _ => false).filterMap fun c =>
      match c with | .w w => some w | _ => none
    let head := match head with
      | a :: r => if a == w!"a" || a == w!"an" then r else head
      | [] => []
    -- (with the complement of the noun after its variable, `a relation $R$ on $X$`)
    let comp : Option (Codes × List MTok) := match subj.dropWhile fun c => match c with | .w _ => true | _ => false with
      | [.m _, .w p, .m ts] => some (p, ts)
      | _ => none
    let objs : List (List Codes × List Codes × Option (Codes × List MTok)) :=
      if noun && !head.isEmpty && !name.contains w!"-" then names.map (·, head, comp) else []
    modify fun st => { st with notions := st.notions ++ names.map (·, i), notionSubject := some s }
    modify fun st => { st with objNouns := st.objNouns ++ objs }
    return ([i], [])
  -- `Let $G$ be a group. We say that $G$ is NAME if …`: a notion of the objects of that
  -- variable of the result: an object is NAME if it is, for some values of the others
  let envSubj : Option Nat := match subj with
    -- (a letter that this result binds is that variable, also where an earlier definition
    -- had a subject of the same name)
    | [.m [.id v]] => env.findIdx? (·.name == v)
    | _ => none
  if let some k := envSubj then
    let some b := env[k]? | fail E.unsupported
    let body ← match cond, clauseBody with
      | .clause _, some cb => cb (scopeOf env)
      | _, _ => notionBody (scopeOf env) cond
    -- (a type as the subject: the notion is a statement about the type, with the classes it
    -- was bound with; what the result asks beyond them is part of the notion, `addGlob`)
    let ofType : Bool := match b.ty with | .kind _ => true | _ => false
    -- (what the result asks of its other types beyond their structures, `Let $V$ be a finite
    -- set`: part of the notion, as of a notion of the objects of a noun phrase above)
    let extras ← env.mapM kindExtra
    -- (the other variables of the result that the notion names, or that the binder of its
    -- subject names, are its parameters, as of a notion of the objects of a noun phrase
    -- above; not of a notion of types)
    let uses : List Bool := if ofType then env.map fun _ => false else
      ((List.range env.length).zip (notionUses env body)).map fun (j, d) => j != k && d
    let params : List BindInfo := (env.zip uses).filterMap fun (e, u) => if u then some e else none
    let m := params.length
    let chain := ((List.range env.length).zip (env.zip extras)).foldr (fun (jbx : Nat × BindInfo × Tm) acc =>
        let jb : Nat × BindInfo := (jbx.1, jbx.2.1)
        let inner := match jb.2.pred with
          | some q => Tm.and (.app q (.loc 0)) acc
          | none => acc
        if jb.1 == k then Tm.app (.lam jb.2.ty .tt (if ofType then acc else inner)) (.loc k)
        else match jb.2.ty with
          | .kind _ => Tm.subst .tt 0 (Tm.mkAnd jbx.2.2 acc)
          | _ =>
            if uses.getD jb.1 false then
              let no := ((uses.take jb.1).filter id).length
              Tm.app (.lam jb.2.ty .tt inner) (.loc (jb.1 + 1 + (m - 1 - no)))
            else Tm.ex jb.2.ty inner) body
    let gty : Ty := params.foldr (fun e acc => .fn e.ty acc) (.fn b.ty .prop)
    let i ← addGlob ⟨[], gty, (params.map fun _ => none) ++ [none], false, 1⟩
      (params.foldr (fun e acc => .lam e.ty .tt acc) (.lam b.ty (if ofType then holdsAt b.pred (.loc 0) else .tt) chain))
    if !params.isEmpty then
      modify fun st => { st with implicits := st.implicits ++ [(i, params.map (·.name))] }
      if let some sh ← objShape b.name then
        modify fun st => { st with notionShapes := st.notionShapes ++ [(i, sh)] }
    let names := [name] ++ (if abbr.isEmpty then [] else [abbr])
    modify fun st => { st with notions := st.notions ++ names.map (·, i) }
    -- (`We call $D$ a NAME if …`: a noun, `$D$ is a NAME`)
    if noun && !ofType && !name.contains w!"-" then
      modify fun st => { st with objNouns := st.objNouns ++ names.map (·, [], none) }
    if ofType then addKindNotion i b names noun
    return ([i], [])
  let s ← match subj with
    | [.m [.id v]] => match (← get).notionSubject with
      | some b => if b.name == v then pure b else fail E.free v
      | none => fail E.free v
    | np => nounPhrase np
  if s.name.isEmpty then fail E.unsupported
  let body ← match cond, clauseBody with
    | .clause _, some cb => cb (scopeOf [s])
    | _, _ => notionBody (scopeOf [s]) cond
  let i ← addGlob ⟨[], .fn s.ty .prop, [s.pred], false, 1⟩ (.lam s.ty (holdsAt s.pred (.loc 0)) body)
  let names := [name] ++ (if abbr.isEmpty then [] else [abbr])
  -- (a notion of types, `A ring $R$ is called reduced if …`: a word for types from here on)
  if let .kind _ := s.ty then
    modify fun st => { st with notions := st.notions ++ names.map (·, i), notionSubject := some s }
    addKindNotion i s names noun
    return ([i], [])
  modify fun st => { st with notions := st.notions ++ names.map (·, i), nouns := st.nouns ++ asNoun i, notionSubject := some s }
  pure ([i], [])

/-- The form of a verb after a singular subject, from its form after `to`: `dominate` ↦
`dominates`, `pass` ↦ `passes`, `satisfy` ↦ `satisfies`. -/
def verbThird (w : Codes) : Codes :=
  let ends (s : Codes) : Bool := s.length ≤ w.length && w.drop (w.length - s.length) == s
  let vowel (c : Nat) : Bool := [97, 101, 105, 111, 117].contains c
  if ends w!"y" && w.length ≥ 2 && !vowel (w.getD (w.length - 2) 97) then w.dropLast ++ w!"ies"
  else if ends w!"s" || ends w!"x" || ends w!"z" || ends w!"ch" || ends w!"sh" || ends w!"o" then w ++ w!"es"
  else w ++ w!"s"

/-- The forms after `to` of a verb whose form after a singular subject is `w` (`dominates` ↦
`dominate`): the words that `verbThird` takes to `w`. None for a word that is no such form. -/
def verbBases (w : Codes) : List Codes :=
  let n := w.length
  let cands : List Codes := (if n > 1 then [w.take (n - 1)] else []) ++ (if n > 2 then [w.take (n - 2)] else []) ++
    (if n > 3 then [w.take (n - 3) ++ w!"y"] else [])
  cands.filter fun b => verbThird b == w && b != w!"be" && b != w!"have" && b.length > 1

/-- The forms of a verb after `is` and before `by` (`dominated`, `fixed`, `mapped`) and its
forms on `-ing` (`dominating`, `mapping`), from its form after `to`: those of a regular verb
(a final consonant after one vowel may be doubled). A verb with other forms (`beaten`) is
read in the forms of its definition alone. -/
def verbParticiples (b : Codes) : List Codes × List Codes :=
  let vowel (c : Nat) : Bool := [97, 101, 105, 111, 117].contains c
  let n := b.length
  let last := b.getD (n - 1) 0
  let prev := b.getD (n - 2) 0
  let prev2 := b.getD (n - 3) 0
  if n < 2 then ([], []) else
  if last == 101 then
    -- (`dominate`: `dominated`, `dominating`; `agree`: `agreeing`; `tie`: `tying`)
    ([b ++ w!"d"], [if prev == 101 then b ++ w!"ing" else if prev == 105 then b.take (n - 2) ++ w!"ying" else b.dropLast ++ w!"ing"])
  else if last == 121 && !vowel prev then ([b.dropLast ++ w!"ied"], [b ++ w!"ing"])
  else
    let doubled := !vowel last && vowel prev && !vowel prev2 && ![119, 120, 121].contains last
    ([b ++ w!"ed"] ++ (if doubled then [b ++ [last] ++ w!"ed"] else []),
     [b ++ w!"ing"] ++ (if doubled then [b ++ [last] ++ w!"ing"] else []))

/-- The place of the verb among the words of a verb of the article: after its adverbs
(`strictly dominates`; `base`: the words are as after `to`, where a word on `ly` before a
word that is no preposition is an adverb, `strictly dominate`, and `multiply by` is a verb). -/
def verbPos (base : Bool) (ws : List Codes) : Nat :=
  let ly (w : Codes) : Bool := w.length > 3 && w.drop (w.length - 2) == w!"ly"
  let preps := [w!"with", w!"on", w!"to", w!"from", w!"in", w!"at", w!"by", w!"over", w!"under", w!"into", w!"onto",
    w!"through", w!"against", w!"above", w!"below", w!"of", w!"for", w!"across", w!"along", w!"around", w!"between",
    w!"upon", w!"after", w!"before"]
  if base then
    match ws with
    | w :: v :: _ => if ly w && !preps.contains v then 1 else 0
    | _ => 0
  else (ws.takeWhile ly).length

/-- The words of a verb of the article as after a singular subject (`dominates`, `commutes
with`, `strictly dominates`), and as after `to` (`dominate`): from either (`base`: from the
second); only the verb changes. No second form: the words are no such form. -/
def verbForms (base : Bool) (ws : List Codes) : List Codes × List (List Codes) :=
  let k := verbPos base ws
  match ws[k]? with
  | none => (ws, [])
  | some w =>
    let put (v : Codes) : List Codes := ws.take k ++ [v] ++ ws.drop (k + 1)
    if base then (put (verbThird w), [ws]) else (ws, (verbBases w).map put)

/-- Are the words of a verb read after a formula as a verb for the article to define? Not a
word that the grammar reads with a meaning of its own (`vanishes`, `divides`, `converges
to`), nor one that goes on with the sentence: the article cannot define those. -/
def verbFree (third : List Codes) (obj : Bool) : Bool :=
  let cs : List Chunk := [.m [.id w!"x"]] ++ third.map Chunk.w ++ (if obj then [.m [.id w!"y"]] else []) ++ [.p 46]
  match Grammar.sentence cs with
  | some (.claims _ _ [cl]) => (match cl.clause with | .verb _ _ _ _ _ => true | _ => false)
  | _ => false

/-- The finding for a verb that the article cannot define. -/
def verbTaken (third : List Codes) : Codes :=
  quoted third ++ w!" after a formula is read with a meaning of its own, or goes on with the sentence, and the article cannot define it as a verb: choose another word, or state the notion with a name (… is called NAME if …)"

/-- `A NP $x$ is called [a] NAME of [a NP] $y$ if COND.`: a notion of two objects, the
subject `x` and the object `y` after the preposition (a noun phrase with its letter, or a
letter of the result). It is a definition `λ x y, COND` of the article, and from here on a
word of the vocabulary of this article: after `a`/`an` a noun with a complement (`a strict
divisor of $n$`, `let $d$ be a strict divisor of $n$`, `every strict divisor of $n$`, `$2$
is a strict divisor of $6$`), else a phrase after its noun (`$u$ is adjacent to $v$`, `a
vertex adjacent to $v$`). The condition names the two objects, and types that the result
binds; another variable of the result in it is not read. -/
def defRelNotion (subj : List Chunk) (name : List Codes) (prep : Codes) (obj : List Chunk) (cond : NotionCond)
    (clauseBody : Option (Scope → M Tm)) (noun : Bool) (verb : Option Bool := none) : M (List Nat × List Nat) := do
  let st0 ← get
  -- a verb (`We say that $x$ dominates $y$ if …`): its words as after a singular subject, and
  -- as after `to`; only the first word changes
  let (third, bases) : List Codes × List (List Codes) := match verb with
    | some base => verbForms base name
    | none => (name, [])
  if verb.isSome && bases.isEmpty then
    fail E.finding (w!"the verb of this definition is read after its subject as after `it` (dominates, commutes with), and " ++
      quoted name ++ w!" is no such form: write `We say that $x$ dominates $y$ if …` or `$x$ is said to dominate $y$ if …`")
  if verb.isSome && !verbFree third true then fail E.finding (verbTaken third)
  let env := st0.envBinders
  let outer := scopeOf env
  -- the object: a noun phrase with its letter, or a letter of the result
  let (t, tShift) : BindInfo × Nat ← match obj with
    | [.m [.id v]] => match env.find? (·.name == v) with
      | some b =>
        -- (what the result says of the letter is part of the notion where it names no other
        -- variable of the result)
        if b.pred.any fun q => shift 1 0 q != q then
          fail E.finding (w!"the object $" ++ v ++ w!"$ of this notion is bound in the result with a condition that names another variable: state the notion with a noun phrase for its object (… of a positive integer $" ++ v ++ w!"$)")
        pure (b, 0)
      | none => fail E.free v
    | np => do pure (← nounPhrase np outer, 1)
  if t.name.isEmpty then fail E.unsupported
  let scT : Scope := (t.name, t.ty) :: outer
  -- (the subject: a noun phrase with its letter, or, as the object, a letter of the result,
  -- `Let $x$ and $y$ be real numbers. We say that $x$ dominates $y$ if …`)
  let s ← match subj with
    | [.m [.id v]] => match env.find? (·.name == v) with
      | some b =>
        if (match b.ty with | .kind _ => true | _ => false) then fail E.unsupported
        if b.pred.any fun q => shift 1 0 q != q then
          fail E.finding (w!"the subject $" ++ v ++ w!"$ of this notion is bound in the result with a condition that names another variable: state the notion with a noun phrase for its subject (a positive integer $" ++ v ++ w!"$ …)")
        pure b
      | none => nounPhrase subj scT
    | _ => nounPhrase subj scT
  if s.name.isEmpty then fail E.unsupported
  if s.name == t.name then fail E.finding (w!"the two objects of this notion have the same letter $" ++ s.name ++ w!"$")
  -- (the scope of the condition: the subject `x`, the object `y`, the variables of the result)
  let sc : Scope := (s.name, s.ty) :: scT
  let body ← match cond, clauseBody with
    | .clause _, some cb => cb sc
    | _, _ => notionBody sc cond
  -- `x` is an object of its noun, `y` of its own, and the condition holds
  let full := Elab.conjAll ((match s.pred with | some q => [Tm.app q (.loc 0)] | none => []) ++
    (match t.pred with | some q => [Tm.app (shift tShift 0 q) (.loc 1)] | none => []) ++ [body])
  -- the variables of the result (at 2 and further out): a type that it binds is the type of
  -- the objects; no other variable may be named
  let rec close : Nat → List BindInfo → Tm → M Tm
    | 0, _, acc => pure acc
    | _ + 1, [], acc => pure acc
    | f + 1, b :: more, acc => do
      let acc' := Tm.subst .tt 2 acc
      match b.ty with
      -- (what the result asks of the type beyond its structures, `Let $V$ be a finite set`,
      -- is part of the notion)
      | .kind _ => do close f more (Tm.subst .tt 2 (Tm.mkAnd (shift 2 0 (← kindExtra b)) acc))
      | _ =>
        if shift 1 2 acc' != acc then
          fail E.finding (w!"the condition of a notion of two objects names them only, and this one names $" ++ b.name ++
            w!"$ of the result too: state the notion with the letters of its two objects alone, or as a notion of the one object (… is called NAME if …), which takes the other variables of its result where the word is used")
        close f more acc'
  let core ← close (env.length + 1) env.reverse full
  -- `λ x y, …`: the condition was read with `x` innermost
  let value := Tm.lam s.ty .tt (.lam t.ty .tt
    (Notation.betaApply (.lam t.ty .tt (.lam s.ty .tt core)) [.loc 0, .loc 1]))
  let i ← addGlob ⟨[], .fn s.ty (.fn t.ty .prop), [none, none], false, 1⟩ value
  let rel : Tm := .lam t.ty .tt (.lam s.ty .tt (.app (.app (.glob i) (.loc 0)) (.loc 1)))
  let words : Phrase := name.map PItem.w
  let plural : Phrase := (name.dropLast ++ (name.getLast?.map (· ++ [115])).toList).map PItem.w
  let sTy := s.ty
  let tTy := t.ty
  -- (the word of the article: the definition says everything, also what kind of object `x` is)
  let nounEntry : Noun :=
    { sing := words, plural := plural, ty := sTy, pred := Tm.lam sTy .tt .tt, arg := some ([prep], tTy, rel),
      needsArg := true, field := w!"this article", doc := "a notion of two objects that the article defines" }
  let modEntry : Modifier :=
    { phrase := words ++ [PItem.w prep, PItem.v], prenominal := false, ty := sTy, pred := rel,
      field := w!"this article", doc := "a notion of two objects that the article defines" }
  -- (a verb after its noun: `a real number that dominates $y$`, `an element which commutes
  -- with $g$`)
  -- (and on `-ing`: `a real number dominating $y$`, `an element commuting with $g$`)
  let vk := verbPos true (bases.headD [])
  let formsAt (f : Codes → List Codes) : List (List Codes) := (bases.flatMap fun b => match b[vk]? with
    | some w => (f w).map fun v => b.take vk ++ [v] ++ b.drop (vk + 1)
    | none => []).eraseDups
  let ings := if verb.isSome then formsAt fun w => (verbParticiples w).2 else []
  let verbMod (ph : Phrase) (ty : Ty) (pred : Tm) : Modifier :=
    { phrase := ph, prenominal := false, ty := ty, pred := pred,
      field := w!"this article", doc := "a verb that the article defines" }
  let verbMods : List Modifier := ([w!"that", w!"which"].map fun rw =>
    verbMod ([PItem.w rw] ++ third.map PItem.w ++ [PItem.v]) sTy rel) ++
    ings.map fun ws => verbMod (ws.map PItem.w ++ [PItem.v]) sTy rel
  -- (said of its object, `$y$ is dominated by $x$`, `a real number dominated by $x$`: a verb
  -- that no word follows; the object is the subject of the phrase)
  let pasts := if verb.isSome && (bases.all fun b => vk + 1 == b.length) then formsAt fun w => (verbParticiples w).1 else []
  let relBy : Tm := .lam sTy .tt (.lam tTy .tt (.app (.app (.glob i) (.loc 1)) (.loc 0)))
  let passMods : List Modifier := pasts.map fun ws => verbMod (ws.map PItem.w ++ [PItem.w w!"by", PItem.v]) tTy relBy
  -- (the object before the name, `$k$-smooth`: a word before its noun and after `is`, `a
  -- $2$-smooth integer`, `$n$ is $k$-smooth`)
  let isPrefix := verb.isNone && prep == w!"@prefix"
  let prefixMod : Modifier :=
    { phrase := [PItem.v, PItem.w w!"-"] ++ words, prenominal := true, ty := sTy, pred := rel,
      field := w!"this article", doc := "a notion of two objects that the article defines" }
  modify fun st =>
    let V := st.vocab
    let V : Vocab := if verb.isSome then { V with mods := V.mods ++ verbMods ++ passMods }
      else if isPrefix then { V with mods := V.mods ++ [prefixMod] }
      else if noun then { V with nouns := V.nouns ++ [nounEntry] } else { V with mods := V.mods ++ [modEntry] }
    if verb.isSome then { st with vocab := V, verbs := st.verbs ++ [(third, bases, i)] }
    else if isPrefix then { st with vocab := V, prefixed := st.prefixed ++ [(name, i)] }
    else { st with vocab := V, preds := st.preds ++ [(name, i)] }
  -- a notion about one type that the article binds (`conjugate`, of the elements of a group
  -- `G`) is a word for the objects of every type with the same structures: an entry written
  -- for every type, read at the types bound so far and at those bound from here on
  let st ← get
  if let [n] := (Tm.defTvars st.values).getD i [] then
    let σ : List (Nat × Ty) := [(n, .par 0)]
    let sP := sTy.substTvars σ
    let tP := tTy.substTvars σ
    if sP.hasPar || tP.hasPar then
      let relP : Tm := .lam tP .tt (.lam sP .tt (.app (.app (.globAt i σ) (.loc 0)) (.loc 1)))
      let relByP : Tm := .lam sP .tt (.lam tP .tt (.app (.app (.globAt i σ) (.loc 1)) (.loc 0)))
      let verbModsP : List Modifier := (verbMods.map fun m => { m with ty := sP, pred := relP }) ++
        passMods.map fun m => { m with ty := tP, pred := relByP }
      let G : Generic := if verb.isSome then { mods := verbModsP }
        else if isPrefix then { mods := [{ prefixMod with ty := sP, pred := relP }] }
        else if noun then
          { nouns := [{ nounEntry with ty := sP, pred := Tm.lam sP .tt .tt, arg := some ([prep], tP, relP) }] }
        else { mods := [{ modEntry with ty := sP, pred := relP }] }
      let regs ← Elab.classesOf n
      let others : List (Ty × List Ty) := (st.tyVars.zipIdx.filter fun (_, m) => m != n).map fun (e, m) => (Ty.tvar m, e.2)
      modify fun st => { st with vocab :=
        ({ st.vocab with globNeeds := st.vocab.globNeeds ++ [(i, regs)] }).withGeneric G others }
  pure ([i], [])

/-- `We say that a NP $x$ VERBs if COND.`, `A NP $x$ is said to VERB if COND.`: a verb
without an object that the article defines, a notion of the objects of the noun phrase
(`$x$ VERBs`, `$x$ does not VERB`, `a NP that VERBs`). -/
def defVerb1 (subj : List Chunk) (words : List Codes) (base : Bool) (cond : NotionCond)
    (clauseBody : Option (Scope → M Tm)) : M (List Nat × List Nat) := do
  let (third, bases) := verbForms base words
  if bases.isEmpty then
    fail E.finding (w!"the verb of this definition is read after its subject as after `it` (vanishes, splits), and " ++
      quoted words ++ w!" is no such form: write `We say that $x$ vanishes if …` or `$x$ is said to vanish if …`")
  if !verbFree third false then fail E.finding (verbTaken third)
  -- the notion, under a name that no sentence has
  let key : List Codes := w!"@verb" :: third
  let (ds, cs) ← defNotion subj key [] cond clauseBody false
  let [i] := ds | fail E.unsupported
  let st ← get
  let some g := st.globs[i]? | fail E.unsupported
  let .fn sTy .prop := g.ty | fail E.finding (w!"a verb that the article defines is said of objects, and the subject of this one is a type: state it as a property (… is called NAME if …)")
  if (match sTy with | .kind _ => true | _ => false) then
    fail E.finding (w!"a verb that the article defines is said of objects, and the subject of this one is a type: state it as a property (… is called NAME if …)")
  let verbMods : List Modifier := [w!"that", w!"which"].map fun rw =>
    { phrase := [PItem.w rw] ++ third.map PItem.w, prenominal := false, ty := sTy,
      pred := Tm.lam sTy .tt (.app (.glob i) (.loc 0)),
      field := w!"this article", doc := "a verb that the article defines" }
  modify fun st =>
    let V := st.vocab
    let V : Vocab := { V with mods := V.mods ++ verbMods }
    { st with vocab := V, notions := st.notions.filter (·.1 != key), verbs := st.verbs ++ [(third, bases, i)] }
  pure (ds, cs)

/-- `A NP $f$ belongs to $\mathcal M_\alpha$ if $φ$ for every B`: the class `\mathcal M_\alpha`
(a family over the parameter `α` of its subscript). The generic constants of `φ` are
placed by their conventions. When `φ` uses quantities that depend on a parameter `ℓ`
(`\varepsilon` set for every positive integer `ℓ`) and a constant of `φ` is uniform in
`ℓ`, the class consists of families `ℓ ↦ f_ℓ`: `f` in `φ` is the member at `ℓ`, and `ℓ`
is bound after the constants. -/
def defMember (subj : List Chunk) (cls : MT) (cond : MT) (binds : List Grammar.Bind) :
    M (List Nat × List Nat) := do
  let (key, param) ← match cls with
    | .sub (.id k) (.id p) => pure (k, some p)
    | .id k => pure (k, none)
    | _ => fail E.unsupported
  -- the member: a noun phrase (`function $f:\mathbb R^2\to\mathbb R$` as a map)
  let subj := match subj with
    | .w w :: rest => if w == w!"function" then .w w!"map" :: rest else subj
    | _ => subj
  let s ← nounPhrase subj
  if s.name.isEmpty then fail E.unsupported
  let st ← get
  -- `\forall I\in A\ \exists C_I: φ`: the constants are placed by their conventions
  let isGen (k : Codes) : Bool := st.genericConsts.any fun g =>
    k == g.base || k.take (g.base.length + 1) == g.base ++ [95]
  let (cond, binds) := match cond with
    | .quant true vs dom (.quant false gs _ body) =>
      if !gs.isEmpty && gs.all isGen then (body, binds ++ [Grammar.Bind.every vs dom]) else (cond, binds)
    | .quant false gs _ body => if !gs.isEmpty && gs.all isGen then (body, binds) else (cond, binds)
    | _ => (cond, binds)
  let pScope : List BindInfo := match param with
    | some p => [⟨p, .real, none⟩]
    | none => []
  let cbs ← bindersInfos binds
  let bound := (pScope ++ [s] ++ cbs).map (·.name)
  -- the parameters of the quantities `φ` uses (`ℓ` of `\varepsilon`), with their domains
  let ids := (freeIds 64 bound cond).eraseDups
  let params := ((implicitVars st (ids ++ subKeys 64 cond)).eraseDups.filter (!bound.contains ·))
  let domOf (p : Codes) : Option Tm := (st.implicits.findSome? fun (i, ns) =>
      match ns.idxOf? p with
      | some j => (st.globs[i]?).bind fun g => (g.doms[j]?).join
      | none => none)
  let pbs : List BindInfo := params.map fun p => ⟨p, .real, domOf p⟩
  -- the generic constants of `φ`
  let bases := st.genericConsts.map (·.base)
  let gens := (genericsOf bases 64 cond).filter (fun (k, _) => !(st.globs.any (·.key == k)) && !bound.contains k)
  let gens := gens.foldl (fun acc g => if acc.any (·.1 == g.1) then acc else acc ++ [g]) []
  let convOf (k : Codes) : GenericConst :=
    ((st.genericConsts.filter fun g => k == g.base || k.take (g.base.length + 1) == g.base ++ [95]).getLast?).getD {base := k}
  let gbs : List (BindInfo × GenSpec) := gens.map fun (k, idx) =>
    let g := convOf k
    let pred : Option Tm := if g.sign == 1 then some (.lam .real .tt (.lt (.num 0) (.loc 0)))
      else if g.sign == 2 then some (.lam .real .tt (.le (.num 0) (.loc 0))) else none
    (⟨k, .real, pred⟩, { allowed := idx ++ g.deps, fixedOk := g.fixedOk, uniform := g.uniform, strict := g.strict })
  -- a class of families when a constant is uniform in a parameter
  let family := !pbs.isEmpty && gbs.any fun (_, sp) => pbs.any fun p => !sp.allowed.contains p.name
  if !pbs.isEmpty && !family then fail E.unsupported (params.headD [])
  let some order := placeGenerics gbs (cbs ++ pbs) [] | fail E.unsupported
  let m := order.length
  let fTy : Ty := if family then .fn .real s.ty else s.ty
  -- the scope of `φ`: the parameter, the member (or the family), the binders in order, and
  -- (for a family) the member at `ℓ`
  let outer : Scope := (pScope.map fun b => (b.name, b.ty)).reverse
  let fam : Scope := [(if family then w!"@F" else s.name, fTy)]
  let mid : Scope := (order.map fun (b, _) => (b.name, b.ty)).reverse
  let inner : Scope := if family then [(s.name, s.ty)] else []
  let ψ ← prop (inner ++ mid ++ fam ++ outer) none cond
  let body ← if family then do
      let some (_, ℓ) := pbs.head?.map (fun b => ((), b)) | fail E.unsupported
      let some li := order.findIdx? (fun (b, _) => b.name == ℓ.name) | fail E.unsupported
      -- `(λ f. ψ) (F ℓ)`
      pure (Tm.app (.lam s.ty .tt ψ) (.app (.loc m) (.loc (m - 1 - li))))
    else pure ψ
  let body := wrapMixed order body
  -- the member's own condition (for a family: at every `ℓ`)
  let memberOk : Tm := match s.pred, family, pbs.head? with
    | some q, true, some ℓ =>
      .all .real (.imp (holdsAt ℓ.pred (.loc 0)) (.app (shift 2 0 q) (.app (.loc 1) (.loc 0))))
    | some q, false, _ => .app (shift 1 0 q) (.loc 0)
    | _, _, _ => .tt
  let pred := Tm.lam fTy .tt (if memberOk == .tt then body else .and memberOk body)
  let (value, ty) := match param with
    | some _ => (Tm.lam .real .tt pred, Ty.fn .real (.fn fTy .prop))
    | none => (pred, Ty.fn fTy .prop)
  let i ← addGlob ⟨key, ty, (if param.isSome then [none, none] else [none]), param.isSome, 1⟩ value
  pure ([i], [])

/-- The notion of the article that the words name, and whether they negate it: its name, or
`nonNAME` (also written `non-NAME`) where the article defines `NAME` and no notion of that
name (`nontrivial`: not `trivial`). -/
def notionOf (st : St) (name : List Codes) : Option (List Codes × Bool) :=
  if (st.notions.lookup name).isSome then some (name, false) else
  match name with
  | [w] =>
    if w.take 3 == w!"non" && w.length > 5 && (st.notions.lookup [w.drop 3]).isSome then some ([w.drop 3], true) else none
  | _ => none

/-- A notion of the article applied to a term. -/
def notionApp (x : Tm × Ty) (name : List Codes) (sc : Scope := []) : M Tm := do
  let st ← get
  let nameSaid := name
  let some (name, neg) := notionOf st name | fail E.prose name.flatten
  let wrap (p : Tm) : Tm := if neg then .not p else p
  let some i := st.notions.lookup name | fail E.prose name.flatten
  let some g := st.globs[i]? | fail E.noun ((name.intersperse [32]).flatten)
  -- a notion of types (`A ring $R$ is called reduced if …`), said of a type that the article
  -- binds (`$K$ is reduced`): the statement about that type, which has the structures that
  -- the notion was defined with
  if g.ty == .prop then
    match x with
    | (.lam (.tvar k) .tt .tt, .fn (.tvar _) .prop) =>
      let σ := ((Tm.defTvars st.values).getD i []).map fun n => (n, Ty.tvar k)
      -- (the type has the structures of the notion, or a finding)
      let _ ← Elab.globAt i .prop [] σ
      return wrap (.globAt i σ)
    | _ => fail E.finding (quoted name ++ w!" is a notion of types that the article defines: it is said of a type that a sentence binds ($R$ is " ++
        (name.intersperse [32]).flatten ++ w!", a " ++ (name.intersperse [32]).flatten ++ w!" ring $R$)")
  -- (with the variables of its result that the notion was defined with, those in force here)
  -- (the shape of the object, where it is a variable: its signature or the complement of its noun)
  let obj : Option MT ← match x.1 with
    | .loc j => match sc[j]? with
      | some (k, _) => objShape k
      | none => pure none
    | _ => pure none
  let ps ← notionParams sc i nameSaid obj
  let (t, _) ← tryCatch (applyAll (.glob i) g.ty g.doms (ps ++ [x])) fun e => do
    if e.code == E.type then notionTypeMismatch i nameSaid x.2 else throw e
  pure (wrap t)

/-- The words of a phrase of the vocabulary as they are compared with the words of a
sentence: a formula of the phrase (`$C^*$`-algebra, `$\sigma$`-compact) is one word, written
between dollar signs. `none`: the phrase has a place for an argument. -/
def phraseKey (ph : Phrase) : Option (List Codes) := ph.mapM fun i => match i with
  | .w w => some w
  | .m ts => some ([36] ++ Grammar.toksName ts ++ [36])
  | _ => none

/-- The words of a sentence as they are compared with a phrase (`phraseKey`): a formula is
one word, a hyphen after it another. -/
def chunkKey (cs : List Chunk) : Option (List Codes) := cs.mapM fun c => match c with
  | .w w => some w
  | .m ts => some ([36] ++ Grammar.toksName ts ++ [36])
  | .p 45 => some w!"-"
  | _ => none

/-- A property of a category of the vocabulary that the sentence names (`the category of groups has
limits`, `Elab.ensureCategory`): a property of types that is a class about a category, whose
structures the vocabulary gives the category `t`. `none` for any other words, and for a sort that
is no such category. -/
def namedProperty (t : Ty) (name : List Codes) : M (Option Tm) := do
  let V := (← get).vocab
  let some have_ := (V.tyClasses.find? fun e => e.1 == t).map (·.2) | return none
  let fits := (V.generic.kindMods.filter fun m => phraseKey m.phrase == some name).filterMap fun m =>
    (kindParts m.pred).bind fun (cls, others) =>
      let at_ := cls.map (Ty.instPars [t])
      let ok (a : Ty) : Bool := !a.hasPar && match a.conApp with
        | some (c, args) => (V.tycon? c).any fun tc =>
          tc.prop && tc.needs.all fun need => V.givesClass have_ (V.needAt need args t [])
        | none => false
      if others.isEmpty && !cls.isEmpty && at_.all ok then some (Elab.conjAll (at_.map Tm.inst)) else none
  match fits.eraseDups with
  | [φ] => pure (some φ)
  | _ => pure none

/-- The finding for the words `name` said of a type, where they are an adjective that has no clear
meaning for its structures (`kindModOpen?`): `$M$ is finite` of a module. -/
def kindOpenOf (x : Tm × Ty) (name : List Codes) : M (Option Codes) := do
  let (.lam (.tvar k) .tt .tt, .fn (.tvar _) .prop) := x | return none
  let V := (← get).vocab
  let cands := (kindModsAt V.generic (name.map Chunk.w)).filter (fun m => phraseKey m.phrase == some name)
  if cands.all (·.notOf.isEmpty) then return none
  let haveK ← Elab.classesOf k
  let haveP := haveK ++ (← Elab.propsOf k)
  let scalars := (haveK.filterMap fun c => match c.conApp with
    | some (j, [s, _]) => if ((V.tycon? j).map (·.args)).any (!·.isEmpty) then some s else none
    | _ => none).eraseDups
  let orders : List (List Ty) := if scalars.length ≤ 1 then [scalars] else scalars.map fun s => [s] ++ scalars.filter (· != s)
  if orders.any fun sc => cands.any (kindModFits V haveP (.tvar k) sc) then return none
  pure ((cands.head?).bind fun m => orders.findSome? fun sc => kindModOpen? V haveP (.tvar k) sc cands m.phrase)

/-- A property of types that is a class of the vocabulary (`Hausdorff`, `connected`,
`finite`), said of a type that the article binds, where the vocabulary has no adjective of
sets for the word: the type has the class (`T2Space X`). `none`: the words are no such
property, or the subject is no type. A class that is a structure (`abelian`: another
multiplication) is not said so. -/
def kindProperty (x : Tm × Ty) (name : List Codes) : M (Option Tm) := do
  if let (.lam t@(.tcon _) .tt .tt, _) := x then return ← namedProperty t name
  if let (.lam t@(.tapp (.tcon _) _) .tt .tt, _) := x then return ← namedProperty t name
  let (.lam (.tvar k) .tt .tt, .fn (.tvar _) .prop) := x | return none
  let V := (← get).vocab
  -- (the words of a phrase, as `name` has them: a formula of the phrase is one word)
  let key (ph : Phrase) : Option (List Codes) := phraseKey ph
  -- a noun of types that the article defines (`A ring $R$ is called a domain if …`), said of
  -- a type (`$K$ is a domain`): the type has the structures of the noun, and the notion holds
  -- of it. A noun of the vocabulary names structures, and is not said so.
  let nounWords : List Codes := match name with
    | w :: rest => if (w == w!"a" || w == w!"an") && !rest.isEmpty then rest else []
    | [] => []
  -- (a word that the article defines is the article's, before one of the vocabulary)
  let ownFirst {α : Type} (field : α → Codes) (xs : List α) : List α :=
    xs.filter (field · == w!"this article") ++ xs.filter (field · != w!"this article")
  let haveK ← Elab.classesOf k
  let scalarsK : List Ty := haveK.filterMap fun c => match c.conApp with
    | some (j, [s, _]) => if ((V.tycon? j).map (·.args)).any (!·.isEmpty) then some s else none
    | _ => none
  let haveP := haveK ++ (← Elab.propsOf k)
  let ownNoun := (ownFirst (·.field) V.generic.kinds).find? (fun n => !nounWords.isEmpty && key n.sing == some nounWords)
  -- a noun of the vocabulary with its adjectives, said of a type that has the structures the
  -- noun names (`$R$ is an integral domain` of a commutative ring, `$K$ is an algebraically
  -- closed field` of a field): the properties of the phrase. A noun that names a structure
  -- which the type was not bound with (`$R$ is a field` of a ring) would be another structure
  -- on it, and is a finding.
  if !nounWords.isEmpty && !(ownNoun.any fun n => ((kindParts n.pred).map (·.2)).any (!·.isEmpty)) then
    let nounAt : Option (Nat × Noun) := (List.range nounWords.length).findSome? fun i =>
      (V.generic.kinds.find? fun n => n.arg.isNone && key n.sing == some (nounWords.drop i)).map fun n => (i, n)
    if let some (i, n) := nounAt then
      let rec adjs : Nat → List Codes → List Modifier → Option (List Modifier)
        | 0, _, _ => none
        | _ + 1, [], acc => some acc
        | f + 1, ws, acc =>
          let cands := V.generic.kindMods.filter fun m => m.prenominal &&
            m.phrase.length ≤ ws.length && key m.phrase == some (ws.take m.phrase.length)
          match cands.foldl (fun (best : Option Modifier) c => match best with
              | some b => if c.phrase.length > b.phrase.length then some c else best
              | none => some c) none with
          | none => none
          | some m0 =>
            let ms := cands.filter (·.phrase == m0.phrase)
            let m := ((ms.find? (kindModFits V haveP (.tvar k) scalarsK)).orElse fun _ =>
              ms.find? fun m => !kindModBarred V haveP m).getD m0
            adjs f (ws.drop m.phrase.length) (acc ++ [m])
      if let some ms := adjs 8 (nounWords.take i) [] then
        if let some parts := ([n.pred] ++ ms.map (·.pred)).mapM kindParts then
          let cls := ((parts.flatMap (·.1)).map (Ty.instPars ([.tvar k] ++ scalarsK.take 1))).eraseDups
          let others := (parts.flatMap (·.2)).map (Tm.instPars ([.tvar k] ++ scalarsK.take 1))
          if !(cls.any Ty.hasPar) then
            let isProp (t : Ty) : Bool := (t.conApp.map (·.1)).any fun c => ((V.tycon? c).map (·.prop)).getD false
            let cname (c : Ty) : Codes := ((c.conApp.map (·.1)).bind fun j => (V.tycon? j).map (·.name)).getD w!"structure"
            -- (a structure that the type was bound without, which the vocabulary also has as
            -- a property of the structures that are there: `$R$ is a field` of a ring)
            let rec asProp (p : Nat) : Ty → Ty
              | .tapp f a => .tapp (asProp p f) a
              | .tcon _ => .tcon p
              | t => t
            let cls := cls.map fun c => if isProp c || V.givesClass haveK c then c else
              match (c.conApp.map (·.1)).bind fun j => (V.tycon? j).bind (·.asProp) with
              | some p => asProp p c
              | none => c
            for c in cls do
              if !isProp c && !V.givesClass haveK c then
                let tname ← Elab.tyName (.tvar k)
                let onProduct ← Elab.isProductType (.tvar k)
                fail E.finding (quoted nounWords ++ w!" names the structure `" ++ cname c ++ w!"`, which " ++ tname ++
                  (if onProduct then w!" was bound without: " ++ Elab.productPlain
                   else w!" was bound without: a type has the structures of the noun that binds it (Let " ++ tname ++ w!" be …)"))
            for a in cls.filter isProp do
              if let some (c, args) := a.conApp then
                for need in ((V.tycon? c).map (·.needs)).getD [] do
                  if !V.givesClass (haveP ++ cls) (V.needAt need args (.tvar k) scalarsK) then
                    fail E.finding (quoted nounWords ++ w!" is said of a type with the structure `" ++
                      (((V.tycon? need).map (·.name)).getD w!"structure") ++ w!"`, which " ++ (← Elab.tyName (.tvar k)) ++ w!" was bound without")
            for o in others do
              if let some c := ((V.needsOf o).filter fun c => !V.givesClass haveK c).head? then
                fail E.finding (quoted nounWords ++ w!" is said of a type with the structure `" ++ cname c ++ w!"`, which " ++
                  (← Elab.tyName (.tvar k)) ++ w!" was bound without")
            -- (what the binder of the type states already is not said again, unless the
            -- phrase says nothing else)
            let props := cls.filter isProp
            let more := props.filter (!haveP.contains ·)
            return some (Elab.conjAll ((if more.isEmpty && others.isEmpty then props else more).map Tm.inst ++ others))
  if let some n := ownNoun then
    let some (cls, others) := kindParts n.pred | return none
    if others.isEmpty then return none
    let have_ ← Elab.classesOf k
    if let some c := ((cls.map (Ty.instPars [.tvar k])).filter fun c => !V.givesClass have_ c).head? then
      let cname := ((c.conApp.map (·.1)).bind fun c => (V.tycon? c).map (·.name)).getD w!"structure"
      fail E.finding (quoted nounWords ++ w!" is a notion that the article defines for a type with the structure `" ++ cname ++
        w!"`, which " ++ (← Elab.tyName (.tvar k)) ++ w!" was bound without")
    return some (Elab.conjAll (others.map (Tm.instPars [.tvar k])))
  -- (an adjective with several meanings: the one whose structures the type has)
  let cands := V.generic.kindMods.filter (fun m => key m.phrase == some name)
  -- (a type over two other types, a module over a ring and a Lie ring module over a Lie
  -- algebra: the meaning that fits over one of them)
  let orders : List (List Ty) := if scalarsK.length ≤ 1 then [scalarsK] else
    scalarsK.eraseDups.map fun s => [s] ++ scalarsK.filter (· != s)
  let fitting := orders.findSome? fun sc => cands.find? (kindModFits V haveP (.tvar k) sc)
  let some m := fitting.orElse (fun _ => cands.head?) | return none
  let some (cls, others) := kindParts m.pred | return none
  -- (a statement about the structure that the type has, `$G$ is abelian` of a type with a
  -- multiplication: the statement at the type, whose structure has what it names)
  if cls.isEmpty && !others.isEmpty then
    let have_ ← Elab.classesOf k
    -- (of a type bound over two other types by one class, `a map-like set $F$ over $X$ and over
    -- $Y$`: a statement that names them, `par 1` and `par 2`, is the statement at the three,
    -- whose structures are those of the three types)
    let overTwo : List Ty := (have_.findSome? fun c => match c.conApp with
      | some (j, [w, s, _]) => if ((V.tycon? j).map (·.args.length)) == some 2 then some [s, w] else none
      | _ => none).getD []
    let three : Bool := !overTwo.isEmpty && others.any fun o => o.anyTy (Ty.hasParAt 2)
    let mut have_ := have_
    if three then
      for u in overTwo do
        if let .tvar m := u then have_ := have_ ++ (← Elab.classesOf m) ++ (← Elab.propsOf m)
    let ts := others.map (Tm.instPars (if three then [.tvar k] ++ overTwo else [.tvar k]))
    for t in ts do
      if let some c := ((V.needsOf t).filter fun c => !V.givesClass have_ c).head? then
        let cname := ((c.conApp.map (·.1)).bind fun j => (V.tycon? j).map (·.name)).getD w!"structure"
        fail E.finding (quoted name ++ w!" is said of a type with the structure `" ++ cname ++ w!"`, which " ++
          (← Elab.tyName (.tvar k)) ++ w!" was bound without")
    return some (Elab.conjAll ts)
  if !others.isEmpty || cls.isEmpty then return none
  let isProp (t : Ty) : Bool := (t.conApp.map (·.1)).any fun c => ((V.tycon? c).map (·.prop)).getD false
  if !cls.all isProp then return none
  -- (a property of a structure that is there, or of a property that the binder states)
  let have_ := haveP
  -- (a property over the other type of the structure, `finite-dimensional` over the scalars
  -- of the vector space)
  let scalars : List Ty := have_.filterMap fun c => match c.conApp with
    | some (j, [s, _]) => if ((V.tycon? j).map (·.args)).any (!·.isEmpty) then some s else none
    | _ => none
  -- (of a type over two other types: over the one whose structure the property is about)
  let scalars : List Ty := match scalars.find? fun s => cls.all fun c0 =>
      match (c0.instPars [.tvar k, s]).conApp with
      | some (c, args) => (((V.tycon? c).map (·.needs)).getD []).all fun need =>
          V.givesClass have_ (V.needAt need args (.tvar k) [s])
      | none => true with
    | some s => [s] ++ scalars.filter (· != s)
    | none => scalars
  let at_ := cls.map (Ty.instPars ([.tvar k] ++ scalars.take 1))
  if at_.any Ty.hasPar then return none
  for a in at_ do
    if let some (c, args) := a.conApp then
      for need in ((V.tycon? c).map (·.needs)).getD [] do
        if !V.givesClass have_ (V.needAt need args (.tvar k) scalars) then
          fail E.finding (quoted name ++ w!" is said of a type with the structure `" ++
            (((V.tycon? need).map (·.name)).getD w!"structure") ++ w!"`, which " ++ (← Elab.tyName (.tvar k)) ++ w!" was bound without")
  pure (some (Elab.conjAll (at_.map Tm.inst)))

/-- A relation of two types that the article binds, said of one about the other in words
(`$G$ is isomorphic to $H$`, `$X$ is homeomorphic to $Y$`): the statement about the two
types, with the structures they were bound with. The words have a meaning for each kind of
structure (of groups, of rings, of modules over the same scalars): the one whose classes
both types have, if it is one. `none`: the words are no such relation, or the subject is no
type. -/
def kindRelation (sc : Scope) (x : Tm × Ty) (np : List Chunk) : M (Option Tm) := do
  let (.lam (.tvar a) .tt .tt, .fn (.tvar _) .prop) := x | return none
  let words := np.takeWhile fun c => match c with | .w _ | .p 45 => true | _ => false
  let [.m ts] := np.drop words.length | return none
  let phrase : Phrase := (words.map fun c => match c with | .w w => PItem.w w | _ => PItem.w w!"-") ++ [PItem.v]
  let V := (← get).vocab
  if !(V.generic.kindMods.any (·.phrase == phrase)) then return none
  let said : Codes := ((words.filterMap fun c => match c with | .w w => some w | _ => none).intersperse [32]).flatten
  -- the other type: a letter that a sentence binds as a type
  let some mt := Math.parseFormula ts | return none
  let y ← term F sc none mt
  let (.lam (.tvar b) .tt .tt, .fn (.tvar _) .prop) := y
    | fail E.finding ([34] ++ said ++ w!"\" is said of two types that sentences bind (two groups, two topological spaces), and the object after it is none")
  Elab.typeRel phrase said a b

/-- Does a phrase of the vocabulary, or a noun of the article, start with the first
word of `np` (after `a`, `an`, `the`)? Otherwise the words are prose. -/
def knownStart (st : St) (np : List Chunk) : Bool :=
  let V := st.vocab
  -- (`of the form $2k+1$`, of numbers)
  if (ofFormOf np).isSome then true else
  let cs := (kw [w!"a"] np <|> kw [w!"an"] np <|> kw [w!"the"] np).getD np
  match cs with
  | .w w :: _ =>
    let starts (p : Phrase) : Bool := p.head? == some (.w w)
    V.nouns.any (fun n => starts n.sing || starts n.plural) || V.mods.any (fun m => starts m.phrase) ||
      V.notions.any (fun n => starts n.name) || st.nouns.any (fun (ws, _) => ws.head? == some w) ||
      st.objNouns.any (fun (ws, _, _) => ws.head? == some w) ||
      -- (a notion of the article before a noun: `$B$ is a full subset of $X$`)
      st.notions.any (fun (ws, _) => ws.head? == some w) ||
      -- (the nouns and adjectives of types: `$K$ is a domain`, `$X$ is Hausdorff`)
      (kindsAt V.generic [.w w]).any (fun n => starts n.sing) || (kindModsAt V.generic [.w w]).any (fun m => starts m.phrase)
  -- (`$1$-Lipschitz`, `$2$-regular`: a modifier that starts with its variable)
  | .m _ :: _ => V.mods.any fun m => match m.phrase.head? with | some .v | some (.f _) => true | _ => false
  | _ => false

/-- The chunks of a name (a hyphen as `-`). -/
def nameChunks (name : List Codes) : List Chunk :=
  name.map fun w => if w == w!"-" then Chunk.p 45 else .w w

/-- The domain of a map bound by a signature in this result or its proof
(`$\\varphi\\colon G\\to H$`), as a predicate in the scope `sc`. -/
def sigDomain (sc : Scope) (k : Codes) : M (Option Tm) := do
  let st ← get
  if (Elab.lookupLocal sc k).isNone then return none
  -- (an infinite sequence `(a_n)`: its terms are those at the natural numbers)
  if st.infSeqs.any (fun (e, n) => n == k && (e == st.curEnv || st.curProved == some e)) then
    return some (.lam .real .tt (.app (.prim .isNat) (.loc 0)))
  match st.sigDoms.find? fun (e, n, _) => n == k && (e == st.curEnv || st.curProved == some e) with
  | some (_, _, d, _) => tryCatch (do let (_, p) ← domainOf false d sc; pure p) fun _ => pure none
  | none => pure none

/-- The codomain of such a map, likewise. -/
def sigCodomain (sc : Scope) (k : Codes) : M (Option Tm) := do
  let st ← get
  if (Elab.lookupLocal sc k).isNone then return none
  match st.sigDoms.find? fun (e, n, _) => n == k && (e == st.curEnv || st.curProved == some e) with
  | some (_, _, _, c) => tryCatch (do let (_, p) ← domainOf false c sc; pure p) fun _ => pure none
  | none => pure none

/-- Does the complement `ts` elaborate to the type of the slot of `in $v$` of `m`? -/
def complementFits (sc : Scope) (m : Modifier) (ts : List MTok) : M Bool := do
  let some mt := Math.parseFormula ts | return false
  let st0 ← get
  let r ← tryCatch (do let (_, t) ← Elab.term 100000 sc none mt; pure (some t)) fun _ => pure none
  set st0
  -- (the slot of `in $v$`, the last one)
  let k := m.phrase.foldl (fun n i => match i with | .v => n + 1 | _ => n) 0
  match r, (Notation.slotTys k m.pred).getLast? with
  | some t, some want => pure (t == want)
  | _, _ => pure false

/-- The complement of the object `x` (`G` of `Let $H$ be a subgroup of $G$`), where the
vocabulary has the adjective `a` relative to a structure (`normal in $G$`). -/
def relativeAdj (sc : Scope) (x : Tm × Ty) (a : Codes) : M (Option (List MTok)) := do
  let st ← get
  let some k := (match x.1 with | .loc i => (sc[i]?).map (fun (p : Codes × Ty) => p.1) | _ => none) | return none
  let some (_, _, ts) := st.complements.find? (fun ((e, n, _) : Nat × Codes × List MTok) => n == k && (e == st.curEnv || st.curProved == some e))
    | return none
  let some m := st.vocab.mods.find? (fun m => m.ty == x.2 && !m.prenominal && m.phrase == [PItem.w a, PItem.w w!"in", PItem.v])
    | return none
  -- (only of an object of the modifier's kind: `closed in $\tau$` is of a topology, not of
  -- the set `\mathbb{R}` that `compact subset of $\mathbb{R}$` names)
  if !(← complementFits sc m ts) then return none
  return some ts

/-- `$\lambda$ is real`, `… is a real number`, said of a real number: every real number is
one, and the article means a number that need not be real (a complex eigenvalue or root), which
the field does not read. -/
def realOfReal (ty : Ty) (ws : List Codes) : M Unit := do
  if ty == .real && [[w!"real"], [w!"real", w!"number"], [w!"real", w!"numbers"], [w!"reals"]].contains ws then
    fail E.finding (w!"says that a real number is real, which every real number is: the article means a number that " ++
      w!"need not be real (a complex eigenvalue or root), which this field does not read; the field complex reads " ++
      w!"`is real` of a complex number")

/-- `[a|an] NP` or `ADJ[, ADJ] [and ADJ]` about the term `x`: a noun of the vocabulary
(with its modifiers), or prenominal modifiers alone. The type of `x` decides between
modifiers with the same words. -/
def vocabPredicate (sc : Scope) (x : Tm × Ty) (cs : List Chunk) : M Tm := do
  -- (of a map between types that the article binds: with the vocabulary's words about maps)
  Elab.ensureMaps x.2
  Elab.ensureSetOf x.2
  -- (of an object of a sort built from two types of the article, a functor `G\circ F`: with the
  -- words about that sort, `Elab.ensureBuiltSort`)
  Elab.ensureBuiltSort x.2
  -- (of a morphism of a sort of the vocabulary that no type of the article builds, the value of a
  -- notion, `the morphism of spectra induced by $f$` where no scheme is bound: with the words
  -- about that sort's morphisms)
  if let .tapp _ (.tcon k) := x.2 then Elab.ensureBuiltSort (.tcon k)
  let V := (← get).vocab
  -- (a noun that the article defines for such objects, with its complement: `$B$ is a blob of
  -- $X$`, the notion before the noun)
  let cs := objNounWords (← get).objNouns cs
  -- (`$n$ is of the form $2k+1$`: the number is a value of the formula)
  if let some (e, []) := ofFormOf cs then
    if x.2 != .real then fail E.type
    let p ← ofFormBody ((w!"@obj", .real) :: sc) w!"@obj" e
    return Notation.betaApply (.lam .real .tt p) [x.1]
  let cs := (kw [w!"a"] cs <|> kw [w!"an"] cs <|> kw [w!"the"] cs).getD cs
  -- (`$\lambda$ is real`, `… is a real number`, of a real number: every real number is one, and
  -- the article means a number that need not be real, a complex eigenvalue or root)
  let ws := cs.filterMap fun c => match c with | .w w => some w | _ => none
  if ws.length == cs.length then realOfReal x.2 ws
  -- (adjectives of an infinite sequence, `$(a_n)$ is increasing and bounded`: properties of
  -- its terms)
  let stS ← get
  let isSeq : Bool := match x with
    | (.loc i, .fn .real .real) => match sc[i]? with
      | some (k, _) => stS.infSeqs.any fun (e, n) => n == k && (e == stS.curEnv || stS.curProved == some e)
      | none => false
    -- (a sequence written by its terms, `$(a_n^2)$`: `subjTerm`)
    | (.lam .real .tt (.cases (.app (.prim .isNat) (.loc 0)) _ (.num 0)), _) => true
    | _ => false
  if isSeq then
    let rec parts : List Chunk → List (List Codes) → List Codes → Option (List (List Codes))
      | [], acc, cur => if cur.isEmpty then none else some (acc ++ [cur])
      | .w w :: r, acc, cur =>
        if w == w!"and" then (if cur.isEmpty then none else parts r (acc ++ [cur]) [])
        else parts r acc (cur ++ [w])
      | .p 44 :: r, acc, cur => if cur.isEmpty then none else parts r (acc ++ [cur]) []
      | .p 45 :: r, acc, cur => parts r acc cur
      | _, _, _ => none
    if let some ps := parts cs [] [] then
      if let some ts := ps.mapM (seqAdjective x.1) then return conjAll ts
  -- (the subject's domain, for a noun of maps meant on one: `$\\varphi$ is a homomorphism`)
  let subjDom : Option Tm ← match x.1 with
    | .loc i => match sc[i]? with
      | some (k, _) => sigDomain sc k
      | none => pure none
    | _ => pure none
  let subjCod : Option Tm ← match x.1 with
    | .loc i => match sc[i]? with
      | some (k, _) => sigCodomain sc k
      | none => pure none
    | _ => pure none
  -- (an adjective of the vocabulary meant on the domain of the subject's signature,
  -- `$f$ is holomorphic` for `f\colon U\to\mathbb{C}`)
  if x.2 != .fn .real .real then
    if let some d := subjDom then
      let ws := cs.filterMap fun c => match c with | .w w => some w | _ => none
      if !ws.isEmpty && cs.all (fun c => match c with | .w _ | .p 45 => true | _ => false) then
        if let some e := V.adjectives.find? (fun e => e.ty == x.2 && e.onDomain && !e.onCodomain &&
            e.words == ws.map Grammar.lower) then
          return Notation.betaApply e.pred [x.1, d]
  -- (of a real function on the domain of its signature, `$f$ is uniformly continuous` for
  -- `f\colon[0,1]\to\mathbb{R}`: the property on that domain)
  if x.2 == .fn .real .real then
    -- (`surjective`, `bijective`: onto the codomain of the signature)
    if let some c := subjCod then
      let ws := cs.filterMap fun c => match c with | .w w => some w | _ => none
      if cs.all (fun c => match c with | .w _ | .p 45 => true | _ => false) then
        if let some body := fnOnto x.1 ws (subjDom.getD (.lam .real .tt .tt)) c then return body
    if let some d := subjDom then
      if d != .lam .real .tt .tt then
        let ws := cs.filterMap fun c => match c with | .w w => some w | _ => none
        if !ws.isEmpty && cs.all (fun c => match c with | .w _ | .p 45 => true | _ => false) then
          if let some body := fnAdjectiveOnNeg x.1 ws d then return body
          -- (an adjective of the vocabulary meant on the domain, `Riemann integrable`)
          if let some e := V.adjectives.find? (fun e => e.ty == x.2 && e.onDomain && !e.onCodomain &&
              e.words == ws.map Grammar.lower) then
            return Notation.betaApply e.pred [x.1, d]
  -- (the noun phrase is read in the scope of the sentence, `$H$ is a subgroup of $G$`; its
  -- predicate is stated where its variable would be bound, one binder further in)
  modify fun st => { st with sigDomPreset := subjDom.map (shift 1 0), sigCodPreset := subjCod.map (shift 1 0),
                             subjTyPreset := some x.2 }
  -- (a modifier of the subject's type with exactly these words is meant, not a noun with
  -- modifiers before it: `$h$ is a subadditive sequence`)
  let exactMod := V.mods.any fun m => m.ty == x.2 && !Notation.hasSlots m.phrase &&
    (match matchPhrase m.phrase cs with | some (none, []) => true | _ => false)
  -- (`$I$ is a prime ideal`, of an ideal `I` of `R`: a prime ideal of `R`, the object of the
  -- subject's complement, where the noun says nothing without one)
  let subjComp : Option (List MTok) := match x.1 with
    | .loc i => (sc[i]?).bind fun (p : Codes × Ty) =>
      (stS.complements.find? fun ((e, n, _) : Nat × Codes × List MTok) => n == p.1 && (e == stS.curEnv || stS.curProved == some e)).map
        fun (q : Nat × Codes × List MTok) => q.2.2
    | _ => none
  let withComp (e : Err) : M (Option BindInfo) := do
    let some ts := subjComp | throw e
    if !cs.all (fun c => match c with | .w _ | .p 45 => true | _ => false) then throw e
    let stC ← get
    let rec tryPreps : List Codes → M (Option BindInfo)
      | [] => do set stC; throw e
      | p :: ps => do
        set stC
        tryCatch (some <$> nounPhrase (cs ++ [.w p, .m ts]) sc) fun _ => tryPreps ps
    tryPreps [w!"of", w!"in", w!"over"]
  let np ← if exactMod then pure none else tryCatch (some <$> nounPhrase cs sc) fun e => do
    tryCatch (withComp e) fun e => do
    modify fun st => { st with sigDomPreset := none, sigCodPreset := none, subjTyPreset := none }
    if e.code == E.ambiguous then throw e else pure none
  modify fun st => { st with sigDomPreset := none, sigCodPreset := none, subjTyPreset := none }
  let np := np.map fun b => if sc.isEmpty then b else { b with pred := b.pred.map (lowerBy 1) }
  -- (a noun of another type: the words may be modifiers of the subject, below)
  let np := np.filter (·.ty == x.2)
  -- a notion with its arguments: `$X$ is the Poisson distribution with mean $\lambda$`
  let notion ← if np.isSome then pure none else do
    let cands := V.notions.filterMap fun n => (Notation.matchSlots n.name cs []).map fun a => ((n, a), [])
    let elabArgs (args : List (List MTok)) : M (List (Tm × Ty)) := args.mapM fun a => do
      let some m := Math.parseFormula a | fail E.unsupported
      term F sc none m
    let fits (na : Notion × List (List MTok)) : M Unit := do
      let (_, vty) ← applyAll na.1.value na.1.ty na.1.doms (← elabArgs na.2)
      if vty != x.2 then fail E.type
    match ← theMeaningBy (fun (na : Notion × List (List MTok)) => (na.1.ty, na.1.value)) (·.1.field) fits cs cands with
    | some ((n, args), _) => do
      let ts ← elabArgs args
      let (v, vty) ← applyAll n.value n.ty n.doms ts
      if vty != x.2 then fail E.type
      if vty == .real then pure (some (Tm.eq x.1 v))
      else if vty == .fn .real .real then
        pure (some (Tm.all .real (.eq (.app (shift 1 0 x.1) (.loc 0)) (.app (shift 1 0 v) (.loc 0)))))
      -- (an object of a vocabulary's type: `$G$ is the complete graph on $5$ vertices`)
      else if Elab.isBase vty then pure (some (Tm.eq x.1 v))
      -- (a set, `$H$ is the center of $G$`: the same elements; an object of a type that the
      -- article binds or of a sort built from such types, `$F$ is the identity functor of $C$`:
      -- the equation, as `$F$ is equal to the identity functor of $C$`)
      else if Elab.isPredTy vty then pure (some (Elab.setEq vty x.1 v))
      else pure (some (← Elab.relTm .eq x (v, vty)))
    | none => pure none
  match np, notion with
  | _, some p => pure p
  | some b, _ =>
    if !b.name.isEmpty then fail E.unsupported b.name
    if b.ty != x.2 then fail E.type
    pure (holdsAt b.pred x.1)
  | none, none =>
    let rec adjs : Nat → List Chunk → List Tm → M (List Tm)
      | 0, _, _ => fail E.unsupported
      | _ + 1, [], acc => pure acc.reverse
      | f + 1, cs, acc => do
        let cs := ((punct 44 cs).bind fun r => (kw [w!"and"] r).getD r |> some).getD cs
        let cs := (kw [w!"and"] cs).getD cs
        if cs.isEmpty then pure acc.reverse else
        -- (`$(x_n)$ is a Cauchy sequence`, of a sequence in a space: after the adjectives, a noun
        -- of the subject's own objects, which says nothing more, `sequence in $X$`)
        if !acc.isEmpty && V.nouns.any (fun n => n.ty == x.2 &&
            ((n.sing.filterMap fun i => match i with | .w w => some w | _ => none).take (wordsOf cs).length == wordsOf cs ||
             (n.plural.filterMap fun i => match i with | .w w => some w | _ => none).take (wordsOf cs).length == wordsOf cs)) &&
            cs.all (fun c => match c with | .w _ => true | _ => false) then pure acc.reverse else
        -- (`$H$ is normal`, of a subgroup `H` of `G`: normal in `G`, where the vocabulary has the
        -- adjective relative to a structure)
        let cs : List Chunk ← match cs with
          | .w a :: rest => do
            let followed := match rest with | .w w :: _ => w == w!"in" | _ => false
            let rel ← if followed then pure none else relativeAdj sc x a
            match rel with
            | some ts => pure ([Chunk.w a, Chunk.w w!"in", Chunk.m ts] ++ rest)
            | none => pure cs
          | _ => pure cs
        -- (`$v$ is of even degree`, of a vertex `v` of `G`: a modifier `of even degree in $v$`
        -- that the words begin, of the object of the subject's complement)
        let cs : List Chunk ← do
          let stR ← get
          let direct := V.mods.any fun m => m.ty == x.2 && (if Notation.hasSlots m.phrase then
              (Notation.matchPrefix m.phrase cs []).isSome else (matchPhrase m.phrase cs).isSome)
          let key : Option Codes := match x.1 with
            | .loc i => (sc[i]?).map fun (p : Codes × Ty) => p.1
            | _ => none
          let comp? : Option (List MTok) := key.bind fun k =>
            (stR.complements.find? fun ((e, n, _) : Nat × Codes × List MTok) => n == k && (e == stR.curEnv || stR.curProved == some e)).map
              fun (q : Nat × Codes × List MTok) => q.2.2
          match comp?, direct with
          | some ts, false =>
            let cands := V.mods.filterMap fun m => if m.ty != x.2 || m.prenominal then none else
              match m.phrase.reverse with
              | .v :: .w i :: front =>
                if i != w!"in" || front.isEmpty then none else
                (Notation.matchPrefix front.reverse cs []).bind fun (_, r) =>
                  let next := match r with | .w w :: _ => w == w!"in" | _ => false
                  if next then none else some (m, cs.take (cs.length - r.length) ++ [Chunk.w w!"in", Chunk.m ts] ++ r)
              | _ => none
            let fitting ← cands.filterM fun (m, _) => complementFits sc m ts
            pure ((fitting.head?.map (·.2)).getD cs)
          | _, _ => pure cs
        -- (a modifier that follows its noun is stated too: `$x$ is orthogonal to $y$`, `$S$ is of measure zero`)
        let cands := V.mods.filterMap fun m => if m.ty == x.2 then
            if Notation.hasSlots m.phrase then (Notation.matchPrefix m.phrase cs []).map fun (_, r) => (m, r) else
            (matchPhrase m.phrase cs).bind fun (v, r) => if v.isNone then some (m, r) else none
          else none
        -- (several fields with the words: those whose variables the formulas fit, `dense in
        -- $[0,1]$` of a set of numbers, `dense in $\tau$` of a topology)
        let fitsSlots (m : Modifier) : M Bool := do
          if !Notation.hasSlots m.phrase then return true
          let some (args, _) := Notation.matchPrefix m.phrase cs [] | return false
          let st ← get
          let ok ← tryCatch (do
              for (a, t) in args.zip (Notation.slotTys args.length m.pred) do
                let some mt := Math.parseFormula a | fail E.unsupported
                let v ← term F sc none mt
                let _ ← slotArg v t
              pure true) fun _ => pure false
          set st
          pure ok
        let cands ← if (cands.map (·.1.field)).eraseDups.length > 1 then do
            let fit ← cands.filterM fun (m, _) => fitsSlots m
            pure (if fit.isEmpty then cands else fit)
          else pure cands
        -- (several meanings of one field with the words, which `theMeaning` refuses: an entry
        -- of two types read at several pairs of types whose first is the subject's, `$c$ is
        -- scalar-regular on $M$` of a ring with two modules over it. The one whose variables
        -- the formulas fit is meant, where it is one, as of a notion, `theMeaningBy`)
        let cands ← match (cands.map (·.2.length)).min? with
          | none => pure cands
          | some k => do
            let best := cands.filter (·.2.length == k)
            let distinct := best.foldl (fun (acc : List (Modifier × List Chunk)) c =>
              if acc.any (fun d => d.1.pred == c.1.pred) then acc else acc ++ [c]) []
            if distinct.length ≤ 1 then pure cands else
            let fit ← distinct.filterM fun (m, _) => fitsSlots m
            pure (if fit.length == 1 then fit else cands)
        match ← theMeaning (fun (m : Modifier) => m.pred) (·.field) cs cands with
        | some (m, r) =>
          -- (`$G$ is $3$-regular`: a modifier with variables, of their values)
          let some (args, _) := (if Notation.hasSlots m.phrase then Notation.matchPrefix m.phrase cs [] else some ([], r))
            | fail E.type
          let ts ← (args.zip (Notation.slotTys args.length m.pred)).mapM fun (a, t) => do
            let some mt := Math.parseFormula a | fail E.unsupported
            let v ← term F sc none mt
            slotArg v t
          -- (a modifier of maps meant on the domain, and the codomain, of the subject's signature)
          if m.onDomain then
            let some d := subjDom | fail E.type
            if m.onCodomain then
              let some c := subjCod | fail E.type
              adjs f r (Notation.betaApply m.pred [d, c, x.1] :: acc)
            else adjs f r (Notation.betaApply m.pred [d, x.1] :: acc)
          else
          adjs f r ((if Notation.hasSlots m.phrase then Notation.betaApply m.pred (ts ++ [x.1]) else Tm.app m.pred x.1) :: acc)
        | none => do
          lacksClass cs (some x.2) []
          fail E.noun ((wordsOf cs).intersperse [32]).flatten
    let ps ← adjs (cs.length + 1) cs []
    pure (conjAll ps)

def disjAll : List Tm → Tm
  | [] => .not .tt
  | [p] => p
  | p :: ps => .or p (disjAll ps)

/-! ## Standard adjectives -/

/-- `∀ x, A x → D x`: the domain `A` named by `on $A$` lies in the domain `D` of a
definition (the property of the function on `A` is then about its defined values). -/
def within (ty : Ty) (a d : Tm) : Tm :=
  .all ty (.imp (.app (shift 1 0 a) (.loc 0)) (.app (shift 1 0 d) (.loc 0)))

/-- `ADJ [on $A$]` about a term `t` of type `ty`: a property of a number, of a set of
points of the plane, of a real function (on its domain or on `A`), of a quantity of
functions on the unit square (on the class of its definition, or on `A`), or of a
class of such functions. -/
def adjectiveTmCore (sc : Scope) (t : Tm) (ty : Ty) (defDom : Option Tm) (a : List Codes)
    (on : Option MT) (defCod : Option Tm := none) : M Tm := do
  if ty == .real then
    if on.isSome then fail E.unsupported
    if a == [w!"positive"] then pure (.lt (.num 0) t)
    else if a == [w!"negative"] then pure (.lt t (.num 0))
    else if a == [w!"nonnegative"] then pure (.le (.num 0) t)
    else if a == [w!"nonpositive"] then pure (.le t (.num 0))
    -- (`$x$ is zero`, `the Lebesgue measure of $A$ is zero`)
    else if a == [w!"zero"] then pure (.eq t (.num 0))
    else fail E.type
  else if ty == .fn .real (.fn .real .prop) then
    if on.isSome then fail E.unsupported
    if a == [w!"compact"] then pure (Tm.app (.prim .compact2) t)
    else if a == [w!"convex"] then pure (Tm.app (.prim .convex2) t)
    else if a == [w!"centrally", w!"symmetric"] then pure (Tm.app (.prim .symm2) t)
    else if a == [w!"closed"] then pure (Tm.app (.prim (.setProp .closed)) t)
    else if a == [w!"open"] then pure (Tm.app (.prim (.setProp .isOpen)) t)
    else if a == [w!"bounded"] then pure (Tm.app (.prim (.setProp .bounded)) t)
    else if a == [w!"connected"] then pure (Tm.app (.prim (.setProp .connected)) t)
    else fail E.type
  else if ty == .fn .real .real then
    let p : Option Prim :=
      if a == [w!"continuous"] then some .continuousOn
      else if a == [w!"concave"] then some .concaveOn
      else if a == [w!"strictly", w!"increasing"] then some .strictMonoOn
      else ([([w!"convex"], FnProp.convex), ([w!"strictly", w!"convex"], .strictConvex),
          ([w!"strictly", w!"concave"], .strictConcave), ([w!"strictly", w!"decreasing"], .strictAnti),
          ([w!"nondecreasing"], .monotone), ([w!"nonincreasing"], .antitone), ([w!"bounded"], .bounded),
          ([w!"increasing"], .monotone), ([w!"decreasing"], .antitone),
          ([w!"nonnegative"], .nonneg), ([w!"positive"], .pos), ([w!"differentiable"], .differentiable),
          ([w!"continuously", w!"differentiable"], .contDiff), ([w!"injective"], .injective),
          ([w!"lower", w!"semicontinuous"], .lowerSemicont), ([w!"upper", w!"semicontinuous"], .upperSemicont),
          ([w!"lipschitz"], .lipschitz)].lookup a).map Prim.fnProp
    -- (`monotone`: nondecreasing or nonincreasing)
    let p2 : Option (Prim × Prim) := if a == [w!"monotone"] then some (.fnProp .monotone, .fnProp .antitone)
      else if a == [w!"strictly", w!"monotone"] then some (.strictMonoOn, .fnProp .strictAnti) else none
    if let some (p, q) := p2 then
      let own := defDom.getD (.lam .real .tt .tt)
      match on with
      | none => return .or (Tm.app (.app (.prim p) t) own) (Tm.app (.app (.prim q) t) own)
      | some _ => fail E.unsupported
    -- (`surjective` and `bijective` of a function with a signature `f\colon X\to Y`: onto `Y`,
    -- from `X`)
    if on.isNone then
      if let some c := defCod then
        if let some body := fnOnto t a (defDom.getD (.lam .real .tt .tt)) c then return body
    -- (the other standard words, `constant`, `uniformly continuous`, `negative`, …, and the
    -- vocabulary's adjectives meant on a domain, `Riemann integrable`: on the domain)
    if p.isNone then
      let d ← match on with
        | some m => do let (_, d) ← domainOf true m sc; pure (d.getD (.lam .real .tt .tt))
        | none => pure (defDom.getD (.lam .real .tt .tt))
      if let some body := fnAdjectiveOnNeg t a d then return body
      if let some e := (← get).vocab.adjectives.find? (fun e => e.ty == ty && e.onDomain && !e.onCodomain && e.words == a) then
        return Notation.betaApply e.pred [t, d]
    let some p := p | fail E.type
    let own := defDom.getD (.lam .real .tt .tt)
    match on with
    | none => pure (Tm.app (.app (.prim p) t) own)
    | some m => do
      let (_, d) ← domainOf true m sc
      let d := d.getD (.lam .real .tt .tt)
      let body := Tm.app (.app (.prim p) t) d
      pure (match defDom with | some dd => .guard (within .real d dd) body | none => body)
  else
    -- an adjective of the vocabulary, about objects of this type
    let st ← get
    let found := st.vocab.adjectives.filter fun e => e.ty == ty && e.words == a
    match found with
    | [] => fail E.type
    | [e] =>
      if !e.onDomain then
        if on.isSome then fail E.unsupported
        pure (Tm.app e.pred t)
      else
        let dty : Ty := match ty with
          | .fn x _ => .fn x .prop
          | _ => .prop
        let dom : Ty := match ty with
          | .fn x _ => x
          | _ => .prop
        match on with
        | none =>
          let some d := defDom | fail E.unsupported
          if e.onCodomain then
            let some c := defCod | fail E.unsupported
            return Tm.app (.app (.app e.pred t) d) c
          pure (Tm.app (.app e.pred t) d)
        | some m => do
          let (d, dt) ← Elab.term 100000 sc none m
          if dt != dty then fail E.type
          let body := Tm.app (.app e.pred t) d
          pure (match defDom with | some dd => .guard (within dom d dd) body | none => body)
    | _ => fail E.ambiguous ((a.intersperse [32]).flatten)


/-- `adjectiveTmCore`, and where the core language has no such property of the type, the
modifier of the vocabulary with these words (`compact` of a set of real numbers in the
field `realsets`, `even` of a real function in `realfunctions`). -/
def adjectiveTm (sc : Scope) (t : Tm) (ty : Ty) (defDom : Option Tm) (a : List Codes)
    (on : Option MT) (defCod : Option Tm := none) : M Tm := do
  let st0 ← get
  tryCatch (adjectiveTmCore sc t ty defDom a on defCod) fun e => do
    if on.isSome then throw e
    -- (relative to the object's structure, `normal` of a subgroup: `vocabPredicate`)
    if let [w] := a then
      if (← relativeAdj sc (t, ty) w).isSome then throw e
    let m? := st0.vocab.mods.find? fun m => m.ty == ty && !Notation.hasSlots m.phrase && !m.onDomain &&
      m.phrase == a.map PItem.w
    match m? with
    | some m => set st0; pure (Tm.app m.pred t)
    | none => throw e

/-! ## Claim sentences -/

/-- `if $n$ is sufficiently large` about a variable bound before (`bound`): its threshold would
come after it and say nothing; refused. -/
def checkThreshold (bound : List Codes) (bs : List BindInfo) : M Unit := do
  for b in bs do
    if b.name.take 2 == w!"@N" || b.name.take 2 == w!"@d" then
      let v := b.name.drop 2
      if bound.contains v then
        fail E.finding (v ++ w!" is bound before it is said to be sufficiently large or small: say so where it is introduced (for all sufficiently large $" ++ v ++ w!"$)")

/-- `there is $Q=Q(\nu)$ such that …`: `Q` is chosen after the variables its name lists
(bound in `sc`), and after no other. -/
def checkDependence (sc : Scope) (cl : Clause) : M Unit := do
  if let .aliased ps _ := cl then
    let outer := (sc.map (·.1)).filter fun n => !n.isEmpty && n.head? != some 64
    for (al, nm) in ps do
      let deps := match al with
        | .app _ args => args.filterMap Elab.symKey
        | _ => []
      for d in deps do
        if !outer.contains d then fail E.undefined d
      let name := (Elab.symKey nm).getD []
      match outer.find? (!deps.contains ·) with
      | some v => fail E.finding (name ++ w!" is chosen after " ++ v ++ w!", but the sentence says that it depends only on " ++
          ((deps.intersperse w!", ").flatten) ++ w!": list every variable it may depend on, or move the binder of " ++ v ++
          w!" after the constant")
      | none => pure ()

/-- The points of the functions an operator of the field `hilbert` acts on (the interval, or
the sequences of it for an operator on kernels), and the norm and the class `L^2` there. -/
def opParts (iv : IntervalType) (ty : Ty) : M (Ty × Nat × Nat) := do
  let fn1 := Ty.fn iv.ty .real
  let seqT := Ty.fn .real iv.ty
  let kern := Ty.fn seqT .real
  if ty == Ty.fn fn1 fn1 then
    pure (iv.ty, ← liftO iv.norm1 E.unsupported, ← liftO iv.memL2 E.unsupported)
  else if ty == Ty.fn kern kern then
    pure (seqT, ← liftO iv.normSeq E.unsupported, ← liftO iv.isKernel E.unsupported)
  else fail E.type

/-- A class of functions as the object of an operator's phrase: a set (`L^2_0`), or the
subspace of the component `F_S` of a kernel (`H_S`). -/
def opSet (sc : Scope) (m : MT) (fnTy : Ty) : M Tm := do
  let iv ← liftO (← Elab.hilbertIv) E.unsupported
  match m with
  | .app (.id n) [x] =>
    if n == w!"@hsub" then
      match ← term F sc none x with
      | (.app (.app (.const h) _) st, _) =>
        if some h != iv.hoeff then fail E.unsupported
        pure (.app (.const (← liftO iv.hspace E.unsupported)) st)
      | _ => fail E.finding w!"the subspace of a component $F_S$ of a kernel"
    else do
      let (t, ty) ← term F sc none m
      if ty != Ty.fn fnTy .prop then fail E.type
      pure t
  | _ => do
    let (t, ty) ← term F sc none m
    if ty != Ty.fn fnTy .prop then fail E.type
    pure t

/-- `$x$ VERBs [$y$]`: a verb that the article defines, said of its subject and, if it has
one, of its object; other words are prose. -/
def verbTm (sc : Scope) (s : MT) (ws : List Codes) (o : Option MT) (neg base : Bool) : M Tm := do
  -- a verb that the article defines; other words are prose
  let st ← get
  -- (`@by`: the form of the verb after `is` and before `by`, of a verb with no word after it)
  let pass := ws.head? == some w!"@by"
  let ws := if pass then ws.drop 1 else ws
  let cands := st.verbs.filter fun (third, bases, _) =>
    if pass then bases.any fun b =>
      let k := verbPos true b
      k + 1 == b.length && (match b[k]? with
        | some v => (verbParticiples v).1.any fun p => b.take k ++ [p] == ws
        | none => false)
    else if base then bases.contains ws else third == ws
  if cands.isEmpty then
    -- (a verb of the vocabulary: a modifier whose words begin with the verb, `commutes with
    -- $v$`, `divides $v$`, said of the subject with the object as its variable)
    let x ← subjTerm sc s
    Elab.ensureMaps x.2
    Elab.ensureSetOf x.2
    let V := (← get).vocab
    let phrase : Phrase := ws.map PItem.w ++ (if o.isSome then [PItem.v] else [])
    let some md := V.mods.find? (fun (m : Modifier) => !m.prenominal && m.ty == x.2 && m.phrase == phrase)
      | fail E.prose ((ws.intersperse [32]).flatten)
    let args ← match o, md.pred with
      | some om, .lam vt _ _ => do
        let (ot, oty) ← term F sc none om
        pure [← Elab.coerce ot oty vt]
      | _, _ => pure []
    let p := Notation.betaApply md.pred (args ++ [x.1])
    return (if neg then .not p else p)
  let x ← subjTerm sc s
  let y ← match o with
    | some m => do pure [← term F sc none m]
    | none => pure []
  let st1 ← get
  let mut found : List Tm := []
  let mut err : Option Err := none
  for (_, _, i) in cands do
    let some g := st1.globs[i]? | continue
    let arity : Nat := match g.ty with | .fn _ (.fn _ .prop) => 2 | _ => 1
    if arity != 1 + y.length then
      if err.isNone then
        err := some ⟨E.finding, (if arity == 2 then w!"the article defines " ++ quoted ws ++ w!" with an object ($x$ " ++ (ws.intersperse [32]).flatten ++ w!" $y$), and here it has none"
          else w!"the article defines " ++ quoted ws ++ w!" without an object, and here it has one")⟩
      continue
    let r : Except Err Tm ← tryCatch (do
        let (t, _) ← Elab.applyAll (.glob i) g.ty g.doms ([x] ++ y)
        pure (.ok t)) fun e => do
      set st1
      pure (.error e)
    match r with
    | .ok t => found := found ++ [t]
    | .error e => if err.isNone then err := some e
  match found with
  | [t] => pure (if neg then .not t else t)
  | [] => match err with
    | some e => throw e
    | none => fail E.type
  | _ => fail E.ambiguous ((ws.intersperse [32]).flatten)

/-- The clauses of a verb of the article about formulas alone: one, or several that all
hold (`$x$ and $y$ VERB $z$`). -/
def verbFlat (sc : Scope) : Clause → M Tm
  | .verb s ws o neg base => verbTm sc s ws o neg base
  | .both cs => do
    let ps ← cs.mapM fun cl => match cl with
      | .verb s ws o neg base => verbTm sc s ws o neg base
      | _ => fail E.prose
    pure (conjAll ps)
  | _ => fail E.prose

/-- A clause of a verb of the article as `Grammar.verbClause` reads it: about formulas, or
with every or one object of a noun phrase as its object (`$a$ VERBs every NP [that VERBs
…]`, `$a$ VERBs a NP`). -/
def verbClauseTm (sc : Scope) : Clause → M Tm
  | .forEveryNP (.ifClause rc inner) np => do
    let b ← nounPhrase np sc
    if b.name.isEmpty then fail E.unsupported
    let sc' := scopeOf [b] ++ sc
    let h ← verbFlat sc' rc
    let p ← verbFlat sc' inner
    pure (wrap [b] (.imp h p))
  | .forEveryNP inner np => do
    let b ← nounPhrase np sc
    if b.name.isEmpty then fail E.unsupported
    pure (wrap [b] (← verbFlat (scopeOf [b] ++ sc) inner))
  | .existsNP np false (some inner) => do
    let b ← nounPhrase np sc
    if b.name.isEmpty then fail E.unsupported
    let p ← verbFlat (scopeOf [b] ++ sc) inner
    pure (Tm.ex b.ty (match b.pred with
      | some q => .and (.app q (.loc 0)) p
      | none => p))
  | cl => verbFlat sc cl

/-- `every NP VERBs …`, `some NP VERBs …`, `no NP VERBs …`, `not every NP VERBs …`: the
clause of a verb that the article defines about every object, one object or no object of
the noun phrase before it (`Clause.npVerb`). The verb is the first of the article's verbs
that is not in a clause after `that`; such a clause is a condition on the object. -/
def npVerbTm (sc : Scope) (q : Codes) (cs : List Chunk) : M Tm := do
  let st ← get
  let verbs := st.verbs.map (·.1)
  let startsWith (xs : List Chunk) (v : List Codes) : Bool :=
    !v.isEmpty && v.length ≤ xs.length && (v.zip xs).all fun (w, ch) => match ch with | .w w' => w == w' | _ => false
  let afterThat (xs : List Chunk) (i : Nat) : Bool := i > 0 && (match xs[i - 1]? with
    | some (.w w) => w == w!"that" || w == w!"which"
    | _ => false)
  let some i := (List.range cs.length).find? fun i => verbs.any (startsWith (cs.drop i)) && !afterThat cs i
    | fail E.prose
  if i == 0 then fail E.prose
  let npc := cs.take i
  -- (a clause of the noun phrase with a verb of the article: a condition on its object)
  let relAt := (List.range npc.length).find? fun j => afterThat npc j && verbs.any (startsWith (npc.drop j))
  let (head, relc) : List Chunk × Option (List Chunk) := match relAt with
    | some j => (npc.take (j - 1), some (npc.drop j))
    | none => (npc, none)
  let some (np, x) := Grammar.npWithLetter w!"\\npobj" head | fail E.prose
  let parse (xs : List Chunk) : M Clause := match Grammar.clause2 ([.m [.id x]] ++ xs ++ [.p 46]) with
    | some (cl, r) => if Grammar.isEnd r then pure cl else fail E.prose
    | none => fail E.prose
  let inner ← parse (cs.drop i)
  let rel ← match relc with
    | some xs => do pure (some (← parse xs))
    | none => pure none
  let b ← nounPhrase np sc
  if b.name.isEmpty then fail E.unsupported
  let sc' := scopeOf [b] ++ sc
  let p ← verbClauseTm sc' inner
  let h ← match rel with
    | some rc => do pure (some (← verbClauseTm sc' rc))
    | none => pure none
  let all : Tm := wrap [b] (match h with | some hp => .imp hp p | none => p)
  let ex : Tm := Tm.ex b.ty (conjAll ((match b.pred with | some pq => [Tm.app pq (.loc 0)] | none => []) ++ h.toList ++ [p]))
  if q == w!"some" then pure ex
  else if q == w!"no" then pure (.not ex)
  else if q == w!"notevery" then pure (.not all)
  else pure all

mutual
/-- One clause; `rest` are the following clauses of the sentence (for scopes). -/
def clauseTm (c : SentCtx) (sc : Scope) (onVar : Option BindInfo) (lastRhs : Option MT) :
    Clause → M Tm
  | .fact f | .holds f => prop sc none f
  | .absurd => pure (.not .tt)
  -- (the term is defined: `$\sup A$ exists`)
  | .exists_ m => do
    let (t, _) ← term F sc none m
    pure (Tm.defined t)
  -- (`the statement holds for $E$` is given its clauses before it is read: `expandStmt`)
  | .stmtAt _ | .stmtBelow _ => fail E.unsupported
  | .inst v e hyps stmt => do
    let st ← get
    let some j := sc.findIdx? (·.1 == v) | fail E.undefined v
    let ty := ((sc[j]?).map (·.2)).getD .real
    let same : Bool := match e with
      | .id n => n == v
      | _ => false
    if same then
      -- about the variable itself: the statement as it stands (its hypotheses hold here)
      pure (conjAll (← clauseTms c sc onVar lastRhs stmt))
    else
      let (eT, ety) ← term F sc none e
      if ety != ty then fail E.type
      -- the statement about a new variable of the same name, which is then replaced by `E`:
      -- the domain of the variable, the hypotheses of the result about it, and the claims
      let sc' := (v, ty) :: sc
      let bv : Option BindInfo := ((st.resultBinders.lookup c.target).getD []).find? fun b => b.name == v
      let dom : List Tm := match bv.bind (fun b => b.pred) with
        | some p => [Tm.app (shift (j + 2) 0 p) (.loc 0)]
        | none => []
      let hs ← clauseTms c sc' none none hyps
      let ps ← clauseTms c sc' none none stmt
      pure (Tm.subst eT 0 ((dom ++ hs).foldr Tm.imp (conjAll ps)))
  | .extremaOver items f noun v cond => do
    -- the class: the noun as written, or its singular
    let sing := noun.dropLast ++ (noun.getLast?.map singular).toList
    let nouns := (← get).nouns
    let some ni := (lookupWords nouns noun).orElse (fun _ => lookupWords nouns sing)
      | fail E.noun ((noun.intersperse [32]).flatten)
    let gty : Option Ty := ((← get).globs[ni]?).map (·.ty)
    let ty ← match gty with
      | some (.fn a .prop) => pure a
      | _ => fail E.type
    let p := Tm.glob ni
    -- `F` and `φ` about one element (`loc 0`), and about a second one (`loc 0`, the first `loc 1`)
    let sx := (v, ty) :: sc
    let fx ← asReal (← term F sx none f)
    let cx ← prop sx none cond
    let sy := (v, ty) :: (w!"", ty) :: sc
    let fy ← asReal (← term F sy none f)
    let cy ← prop sy none cond
    let parts ← items.mapM fun (isMax, x) => do
      let xv ← asReal (← term F sc none x)
      let x1 := shift 1 0 xv
      let x2 := shift 2 0 xv
      let bound := Tm.all ty (.imp (.app p (.loc 0)) (.imp cx (if isMax then .le fx x1 else .le x1 fx)))
      let uniq := Tm.all ty (.imp (.app p (.loc 0)) (.imp cy (.imp (.eq fy x2) (.eq (.loc 0) (.loc 1)))))
      pure (Tm.and bound (.ex ty (Elab.conjAll [.app p (.loc 0), cx, .eq fx x1, uniq])))
    pure (Elab.conjAll parts)
  | .every vs d body => do
    let bs ← declaredInts (← binderInfosRaw.everyIn sc vs d)
    let p ← prop (scopeOf bs ++ sc) none body
    recordBounds bs body
    pure (wrap bs p)
  | .scoped f vs d eq => do
    let bs ← match d with
      | some d => do declaredInts (← binderInfosRaw.everyIn sc vs d)
      | none => pure []
    -- (`… for all $n\ge N$` of a letter that the formula has as the index of an infinite
    -- sequence of the scope, `$d(x_n,a)<\varepsilon$ for all $n\ge N$`: the natural numbers
    -- from the bound on, as `for all $n$` is every natural number)
    let stI ← get
    let oneSided : Bool := match d with
      | some (.ival lo hi _ _) => Elab.isInfty true hi || Elab.isInfty false lo
      | _ => false
    let bs := if !oneSided then bs else bs.map fun b =>
      let bases := basesIndexedBy b.name 24 f
      let isSeqIndex := b.ty == .real && !bases.isEmpty && bases.all fun k =>
        (Elab.lookupLocal sc k).isSome &&
          stI.infSeqs.any fun (e, n) => n == k && (e == stI.curEnv || stI.curProved == some e)
      if !isSeqIndex then b else
      let nat : Tm := .app (.prim .isNat) (.loc 0)
      { b with pred := some (match b.pred with
          | some q => .lam .real .tt (.and nat (.app (shift 1 0 q) (.loc 0)))
          | none => .lam .real .tt nat) }
    let sc' := scopeOf bs ++ sc
    let p ← prop sc' none f
    if !bs.isEmpty && (inequality f).isSome then modify fun st => { st with lastIneq := some (bs, f) }
    let p ← match eq with
      | some at_ => do
        let ineq ← liftO (inequality f) E.unsupported
        let e ← prop sc' none ineq
        let a ← prop sc' none at_
        pure (Tm.and p (.imp e a))
      | none => pure p
    pure (wrap bs p)
  | .extremum isMax fv s rels => do
    match fv with
    | .chain fm [(.eq, value)] => do
      let st ← subjectTm sc s
      let (core, ty, _) ← extremumTm sc isMax fm value st
      let s' ← coerce st.1 st.2 ty
      let extra ← rels.mapM fun r => match r with
        | .has m => prop sc (some (s', ty)) m
        | .pred ph o => predicate sc (s', ty) ph o
      modify fun st' => { st' with
        extrema := st'.extrema ++ [(c.ctx.env, ⟨isMax, fm, value⟩)], subject := some (s', ty) }
      pure (conjAll (core :: extra))
    | _ => fail E.unsupported
  | .increases (.mapsto pat body) a b => do
    let (aty, apred) ← domainOf false a
    let (bty, bpred) ← domainOf false b
    if bty != .real then fail E.unsupported
    let (fn, _) ← Elab.lam F sc pat [aty] (some .real) body
    let fn := onDomain apred fn
    let fx : Tm := .app (shift 1 0 fn) (.loc 0)
    let into := Tm.all aty (Tm.mkImp (holdsAt apred (.loc 0)) (holdsAt bpred fx))
    let fxx : Tm := .app (shift 2 0 fn) (.loc 1)
    let fyy : Tm := .app (shift 2 0 fn) (.loc 0)
    -- (of an interval type: the order of the numbers)
    let ltA : Tm ← if (← Elab.intervalOf aty).isSome then
        pure (Tm.lt (← coerce (.loc 1) aty .real) (← coerce (.loc 0) aty .real))
      else pure (Tm.lt (.loc 1) (.loc 0))
    let mono := Tm.all aty (.all aty (Tm.mkImp (holdsAt apred (.loc 1)) (Tm.mkImp (holdsAt apred (.loc 0))
      (.imp ltA (.lt fxx fyy)))))
    let onto := Tm.all .real (Tm.mkImp (holdsAt bpred (.loc 0)) (.ex aty (Tm.mkAnd (holdsAt apred (.loc 0))
      (.eq (.app (shift 2 0 fn) (.loc 0)) (.loc 1)))))
    pure (conjAll [into, mono, onto])
  | .deriv d positive cond => do
    let some v := onVar | fail E.referent
    let some rhs := lastRhs | fail E.referent
    let some ip := v.pred | fail E.unsupported
    let (g, _) ← Elab.lam F sc (.id v.name) [.real] (some .real) rhs
    let g := match g with | .lam t _ b => Tm.lam t (.app ip (.loc 0)) b | g => g
    let dt ← asReal (← term F sc none d)
    let ct ← prop sc none cond
    let hd := Tm.app (.app (.app (.app (.prim .hasDerivWithin) g) ip) (.loc 0)) dt
    let sign := if positive then Tm.lt (.num 0) dt else Tm.lt dt (.num 0)
    pure (.and hd (.imp ct sign))
  | .noOther noun x isMax => do
    let ex ← findExtremum c.target isMax
    let some ni := lookupWords (← get).nouns noun | fail E.noun ((noun.intersperse [32]).flatten)
    let xt ← term F sc none x
    let u ← attainsOnly sc ex xt false
    match u with
    | .all ty (.imp p rest) =>
      if p == .app (.glob ni) (.loc 0) then pure u
      else pure (.all ty (.imp (.and (.app (.glob ni) (.loc 0)) p) rest))
    | u => pure u
  | .onlyAttains x => do
    let isMax ← match (← get).topic with
      | .maximum => pure true | .minimum => pure false | .none => fail E.referent
    let ex ← findExtremum c.target isMax
    let xt ← term F sc none x
    attainsOnly sc ex xt true
  -- the phrases of an operator (the field `hilbert`)
  | .fixesConsts op => do
    let iv ← liftO (← Elab.hilbertIv) E.unsupported
    let (t, ty) ← term F sc none op
    let (pt, nrm, mem) ← opParts iv ty
    -- for every number `c`: `\lVert T(c)-c\rVert = 0`
    let cst := Tm.lam pt .tt (.loc 1)
    let diff := Tm.lam pt .tt (.sub (.app (.app (shift 2 0 t) (shift 1 0 cst)) (.loc 0)) (.loc 1))
    pure (.all .real (.guard (.app (.const mem) diff) (.eq (.app (.const nrm) diff) (.num 0))))
  | .mapsInto op dom cod norm => do
    -- (`$f$ maps $A$ into $B$` of a map between types that the article binds: the modifier
    -- `maps … into …` of the vocabulary)
    if norm.isNone then
      let st0 ← get
      let r ← tryCatch (do
          let (t, ty) ← term F sc none op
          let .fn a _ := ty | pure none
          if a == .real then return none
          Elab.ensureMaps ty
          let V := (← get).vocab
          let some md := V.mods.find? (fun (m : Modifier) => !m.prenominal && m.ty == ty &&
              m.phrase == [PItem.w w!"maps", .v, .w w!"into", .v]) | pure none
          let .lam dt _ (.lam ct _ _) := md.pred | pure none
          let (d, dty) ← term F sc none dom
          let (e, ety) ← term F sc none cod
          pure (some (Notation.betaApply md.pred [← Elab.coerce d dty dt, ← Elab.coerce e ety ct, t]))) (fun _ => pure none)
      match r with
      | some p => return p
      | none => set st0
    let iv ← liftO (← Elab.hilbertIv) E.unsupported
    let (t, ty) ← term F sc none op
    let (pt, _, _) ← opParts iv ty
    let fnTy := Ty.fn pt .real
    let d ← opSet sc dom fnTy
    let e ← opSet sc cod fnTy
    let into := Tm.all fnTy (.imp (.app (shift 1 0 d) (.loc 0)) (.app (shift 1 0 e) (.app (shift 1 0 t) (.loc 0))))
    match norm with
    | none => pure into
    | some (atMost, k) => do
      let kt ← asReal (← term F sc none k)
      let onC ← liftO (if pt == iv.ty then iv.opNorm1 else iv.opNormSeq) E.unsupported
      let n := Tm.app (.app (.const onC) t) d
      pure (.and into (if atMost then .le n kt else .eq n kt))
  | .timesId op k dom => do
    let iv ← liftO (← Elab.hilbertIv) E.unsupported
    let (t, ty) ← term F sc none op
    let (pt, nrm, mem) ← opParts iv ty
    let fnTy := Ty.fn pt .real
    let d ← opSet sc dom fnTy
    let kt ← asReal (← term F sc none k)
    -- for every `g` of the set: `\lVert Tg-kg\rVert = 0`
    let diff := Tm.lam pt .tt (.sub (.app (.app (shift 2 0 t) (.loc 1)) (.loc 0)) (.mul (shift 2 0 kt) (.app (.loc 1) (.loc 0))))
    pure (.all fnTy (.imp (.app (shift 1 0 d) (.loc 0)) (.guard (.app (.const mem) diff) (.eq (.app (.const nrm) diff) (.num 0)))))
  | .hasProps sm fromL ms => do
    -- (the definitions of the cited result are visible here)
    if let some l := fromL then
      if let some e := (← get).resultEnvs.lookup l then
        modify fun st => { st with imports := (st.curEnv, e) :: st.imports }
    let (s', ty) ← term F sc none sm
    let ps ← ms.mapM fun m => prop sc (some (s', ty)) m
    pure (conjAll ps)
  | .firstObs g m => do
    let some iv := (← get).vocab.intervals.find? (·.firstObs.isSome) | fail E.unsupported
    let dc ← liftO iv.firstObs E.unsupported
    let (gt, gty) ← term F sc none g
    if gty != Ty.fn (Ty.fn .real iv.ty) (Ty.fn (Ty.fn .real iv.ty) .real) then fail E.type
    let mt ← asReal (← term F sc none m)
    pure (.app (.app (.const dc) gt) mt)
  | .dependsFirst g m => do
    let iv ← liftO (← Elab.hilbertIv) E.unsupported
    let dc ← liftO iv.dependsFirst E.unsupported
    let (gt, gty) ← term F sc none g
    if gty != Ty.fn (Ty.fn .real iv.ty) .real then fail E.type
    let mt ← asReal (← term F sc none m)
    pure (.app (.app (.const dc) gt) mt)
  | .sends (.mapsto (.id v) body) fm gm => do
    let some (ty, p) ← pfDomain 16 fm | fail E.unsupported
    let sc' := (v, ty) :: sc
    let (mt, mty) ← term F sc' none body
    let mt ← coerce mt mty ty
    let lhs ← asReal (← term F sc' (some (mt, ty)) fm)
    let rhs ← asReal (← term F sc' (some (.loc 0, ty)) gm)
    pure (.all ty (.imp (holdsAt p (.loc 0)) (.eq lhs rhs)))
  | .npVerb q cs => npVerbTm sc q cs
  | .verb s ws o neg base => verbTm sc s ws o neg base
  | .pred s ph o => do
    let st ← subjectTm sc s
    let st0 ← get
    tryCatch (predicate sc st ph o) fun e => do
      -- (`$0$ is not a divisor of $n$`: the negation of `is a divisor of $n$`)
      if let w :: rest@(_ :: _) := ph then
        if w == w!"not" then
          set st0
          return .not (← clauseTm c sc onVar lastRhs (.pred s rest o))
      -- (`… is the reciprocal of $x$`, `… is the reciprocal of the determinant of $A$`: the value
      -- of a notion, also of a notion's value)
      let .w t :: _ := ph.map Chunk.w | throw e
      let arg ← match o with
        | .named name (some m) => pure (MT.app (.id w!"@the") (name.map (MT.text ∘ Grammar.lower) ++ [m]))
        | .math m => pure m
        | _ => throw e
      if Grammar.lower t != w!"the" || ph.length < 2 || !(e.code == E.noun || e.code == E.prose || e.code == E.unsupported) then throw e
      set st0
      let outer := MT.app (.id w!"@the") ((ph.drop 1).map (MT.text ∘ Grammar.lower) ++ [.text w!"of", arg])
      let r ← tryCatch (some <$> term F sc none outer) fun _ => pure none
      let some (v, vty) := r | do set st0; throw e
      if vty != st.2 || !(vty == .real || Elab.isBase vty) then do set st0; throw e
      pure (Tm.eq st.1 v)
  | .onlyWith s noun conds var => do
    let some ni := lookupWords (← get).nouns noun | fail E.noun ((noun.intersperse [32]).flatten)
    let (st, sty) ← subjectTm sc s
    -- with a variable, the conditions are about it; otherwise about the subject
    let sc' := (var.getD w!"", sty) :: sc
    let ay ← conds.mapM fun c => match var with
      | some _ => prop sc' none c
      | none => prop sc' (some (.loc 0, sty)) c
    let atS ← conds.mapM fun c => match var with
      | some _ => do pure (Tm.app (.lam sty .tt (← prop sc' none c)) st)
      | none => prop sc (some (st, sty)) c
    let uniq := Tm.all sty (.imp (.app (.glob ni) (.loc 0)) (.imp (conjAll ay) (.eq (.loc 0) (shift 1 0 st))))
    pure (conjAll ([Tm.app (.glob ni) st] ++ atS ++ [uniq]))
  | .everyNP np body inner => do
    let mb := match np with
      | [.m ts] => Grammar.binderMath ts
      | _ => none
    let bs ← match mb with
      -- `every $(x,z)\in[0,1]^2$ satisfies φ`
      | some (vs, d) => binderInfos (.every vs d)
      | none => do
        let b ← nounPhrase np sc
        if b.name.isEmpty then fail E.unsupported
        pure [b]
    -- `… for all $u,v\in A$`, inside
    let ibs := (← inner.mapM binderInfos).flatten
    let p ← prop (scopeOf ibs ++ scopeOf bs ++ sc) none body
    recordBounds (bs ++ ibs) body
    pure (wrap bs (wrap ibs p))
  | .sharp => do
    let some (bs, ms) := (← get).lastBounds | fail E.referent
    let k := bs.length
    -- for every ε > 0 (`loc k` under the binders), some element has `larger - smaller < ε`
    let sc' := scopeOf bs ++ (w!"", .real) :: sc
    let parts ← ms.mapM fun m => do
      let some (a, b) := ineqSides m | fail E.unsupported
      let at_ ← asReal (← term F sc' none a)
      let bt ← asReal (← term F sc' none b)
      let body := Tm.lt (.sub bt at_) (.loc k)
      let exs := bs.foldr (fun bi acc => Tm.ex bi.ty (Tm.mkAnd (holdsAt bi.pred (.loc 0)) acc)) body
      pure (Tm.all .real (.imp (.lt (.num 0) (.loc 0)) exs))
    pure (conjAll parts)
  | .equalityOn s => do
    let some (bs, ineq) := (← get).lastIneq | fail E.referent
    let some e := inequality ineq | fail E.referent
    let sc' := scopeOf bs ++ sc
    let ep ← prop sc' none e
    let (st, sty) ← term F sc' none s
    let k := bs.length
    let rec memb : Tm → Ty → List (Tm × Ty) → M Tm
      | t, .prop, [] => pure t
      | t, .fn a r, (x, xt) :: xs => do memb (.app t (← coerce x xt a)) r xs
      | _, _, _ => fail E.type
    let mem ← memb st sty ((List.range k).reverse.zip (bs.map (·.ty)) |>.map fun (j, t) => (Tm.loc j, t))
    pure (wrap bs (.iff ep mem))
  | .equalityWhen φ => do
    let some (bs, ineq) := (← get).lastIneq | fail E.referent
    let some e := inequality ineq | fail E.referent
    let sc' := scopeOf bs ++ sc
    let ep ← prop sc' none e
    let q ← prop sc' none φ
    pure (wrap bs (.iff ep q))
  | .ifThen cond cl => do
    let h ← prop sc none cond
    let p ← clauseTm c sc onVar lastRhs cl
    pure (.imp h p)
  | .ifClause hyp cl => do
    let h ← clauseTm c sc onVar lastRhs hyp
    let p ← clauseTm c sc onVar lastRhs cl
    pure (.imp h p)
  | .notions s names disj => do
    let st ← get
    -- `$\sum a_n$ converges`: the series of the terms of an infinite sequence `(a_n)` (from
    -- the index `0`; the start does not matter for convergence)
    let s : MT := match s with
      | .app (.id k) args =>
        if k != w!"@sumall" || !(names.all fun n => n == [w!"convergent"] || n == [w!"divergent"] || n == [w!"absolutely", w!"convergent"]) then s else
        let body := args.headD (.num 0)
        let isSeq (a : Codes) : Bool := (Elab.lookupLocal sc a).isSome &&
          st.infSeqs.any fun (e, n) => n == a && (e == st.curEnv || st.curProved == some e)
        let rec idxs : Nat → MT → List Codes
          | 0, _ => []
          | f + 1, m => match m with
            | .sub (.id a) (.id i) => if isSeq a then [i] else []
            | .add x y | .minus x y | .mul x y | .div x y | .frac x y | .sup x y => idxs f x ++ idxs f y
            | .neg x | .abs x => idxs f x
            | .app _ xs => xs.flatMap (idxs f)
            | _ => []
        let v? : Option Codes := match args with
          | [_, .id v] => some v
          | _ => match (idxs 30 body).eraseDups with
            | [v] => some v
            | _ => none
        match v? with
        | some v =>
          if (Elab.lookupLocal sc v).isSome || (idxs 30 body).isEmpty then s
          else .bigop true v (.num 0) (.id w!"\\infty") body
        | none => s
      | _ => s
    -- `$\sum_{k=0}^\infty a_k$ converges` (`is convergent`), `diverges`: of the series
    if let [[w]] := names then
      if w == w!"convergent" || w == w!"divergent" then
        if let .bigop true _ _ _ _ := s then
          if let (.guard (.and _ conv) _, _) ← subjTerm sc s then
            return (if w == w!"convergent" then conv else .not conv)
    -- (`… converges absolutely`, `is absolutely convergent`: the series of the absolute values)
    if names == [[w!"absolutely", w!"convergent"]] then
      if let .bigop true v lo hi body := s then
        if let (.guard (.and _ conv) _, _) ← subjTerm sc (.bigop true v lo hi (.abs body)) then
          return conv
    -- (the entries about maps between the subject's types are read first: `$F$ is pairwise
    -- disjoint`, of a family of subsets)
    let st ← match ← tryCatch (some <$> subjTerm sc s) (fun _ => do set st; pure none) with
      | some x => do Elab.ensureMaps x.2; Elab.ensureSetOf x.2; get
      | none => pure st
    unless names.all (fun n => (notionOf st n).isSome || knownStart st (nameChunks n)) do fail E.prose
    let x ← subjTerm sc s
    for n in names do
      if (notionOf st n).isNone then realOfReal x.2 n
    -- a name the article does not define is an adjective of the vocabulary
    let stNow ← get
    let ps ← names.mapM fun n =>
      if (notionOf stNow n).isSome then notionApp x n sc else do
      -- (what is said of a type is said of its structure, where the vocabulary has the
      -- words for one: `$K$ is infinite` is the class `Infinite K`)
      if let (.lam (.tvar _) .tt .tt, .fn (.tvar _) .prop) := x then
        if let some f ← kindOpenOf x n then fail E.finding f
        let st1 ← get
        let r ← tryCatch (kindProperty x n) fun _ => pure none
        if let some p := r then return p
        set st1
      tryCatch (vocabPredicate sc x (nameChunks n)) fun e => do
        if e.code == E.ambiguous then throw e
        -- (`$X$ is Hausdorff`: a class of types, where no adjective of sets has the word)
        match ← kindProperty x n with
        | some p => pure p
        | none => fail E.prose n.flatten
    pure (if disj then disjAll ps else conjAll ps)
  | .thereIs b cl => do
    -- (the domains may use the variables bound outside: `there are
    -- $\varepsilon_1,\ldots,\varepsilon_N\in\{-1,1\}$`)
    let bs ← binderInfos b (sc.reverse.map fun (n, t) => ⟨n, t, none⟩)
    checkDependence sc cl
    let p ← clauseTm c (scopeOf bs ++ sc) onVar lastRhs cl
    pure (bs.foldr (fun b acc => Tm.ex b.ty (match b.pred with
      | some q => .and (.app q (.loc 0)) acc
      | none => acc)) p)
  | .under b cl => do
    -- the domains may use the variables bound outside (`for every integer $b\ge b_0$`):
    -- each predicate is about the scope outside, applied under its own binder and those
    -- before it
    let items : List (BindInfo × Nat) ← match b with
      | .every vs d => do
        -- (`for every $(x,y)\in K$`: the components, the last with its condition)
        let tupleIn := match d with | .app (.id tup) [_] => tup == w!"@tuplein" | _ => false
        if tupleIn then pure ((← binderInfosRaw.everyIn sc vs d).map (·, 0)) else
        let (ty, p) ← binderDomain vs d sc
        pure ((vs.zip (List.range vs.length)).map fun (v, j) => (⟨v, ty, p⟩, j + 1))
      | .noun np => do pure [(← nounPhrase np sc, 0)]
      | _ => do pure ((← binderInfos b (sc.reverse.map fun (n, t) => ⟨n, t, none⟩)).map (·, 0))
    let bs := items.map (·.1)
    checkThreshold (sc.map (·.1)) bs
    let p ← clauseTm c (scopeOf bs ++ sc) onVar lastRhs cl
    -- (a threshold `@…` of `sufficiently large` is existential)
    pure (items.foldr (fun (bi, k) acc =>
      if bi.name.head? == some 64 then Tm.ex bi.ty (match bi.pred with
        | some q => .and (.app (shift k 0 q) (.loc 0)) acc
        | none => acc)
      else Tm.all bi.ty (match bi.pred with
        | some q => .imp (.app (shift k 0 q) (.loc 0)) acc
        | none => acc)) p)
  | .existsNP np unique cl => do
    -- (`$G$ has a Hamiltonian cycle`, without a noun `Hamiltonian cycle of`: the modifier
    -- `with a Hamiltonian cycle` of the subject)
    let st0 ← get
    let asMod : Option (MT × List Chunk) :=
      if unique || cl.isSome then none else
      let head := np.takeWhile fun ch => match ch with | .w w => w != w!"of" | .p 45 => true | _ => false
      match np.drop head.length with
      | .w o :: .m ts :: tail =>
        -- (`$G$ has a cycle of odd length`: the words after the subject go with the noun,
        -- `with a cycle of odd length`; also with formulas, `$p$ has a root in $\mathbb{C}$`)
        if o != w!"of" || head.isEmpty || !(tail.all fun ch => match ch with | .w _ | .m _ | .p 45 => true | _ => false) then none else
        (Math.parseFormula ts).map fun s => (s, head ++ tail)
      | _ => none
    -- (`there is a unique $y\in C$`: the variable with its domain)
    let mathVar : Option (Codes × MT) := match np with
      | [.m ts] => match Grammar.binderMath ts with
        | some ([v], d) => some (v, d)
        | _ => none
      | _ => none
    let b? ← tryCatch (do
        if let some (v, d) := mathVar then
          let before : List BindInfo := sc.reverse.map fun (n, t) => ⟨n, t, none⟩
          match ← binderInfosRaw (.every [v] d) before with
          | [b] => return some b
          | _ => fail E.unsupported
        -- (a type without a letter, `there is a trivial group`: some type with the structures
        -- of the noun, and what its words say of it)
        if !unique && cl.isNone && np.all (fun ch => match ch with | .w _ | .p 45 => true | _ => false) then
          if let some b ← kindPhrase? np true then return some b
        let b ← match ← pdeNoun np with
          | some [b] => pure b
          | _ => nounPhrase np sc
        pure (some b)) fun e => do
      if !(e.code == E.noun || e.code == E.nounWords || e.code == E.type) || asMod.isNone then throw e
      set st0
      pure none
    match b?, asMod with
    | none, some (s, head) =>
      let first := match head.head? with
        | some (.w w) => (w.head?.map fun ch => [97, 101, 105, 111, 117, 65, 69, 73, 79, 85].contains ch).getD false
        | _ => false
      let art := if first then w!"an" else w!"a"
      let x ← subjTerm sc s
      vocabPredicate sc x ([Chunk.w w!"with", Chunk.w art] ++ head)
    | _, _ =>
    let some b := b? | fail E.unsupported
    -- (`there is a fixed point of $f$`: an object without a name, about which nothing more
    -- is said)
    if b.name.isEmpty && cl.isSome then fail E.unsupported
    if let some cl := cl then checkDependence sc cl
    -- `P x`: the noun phrase and the clause about `x`, where `x` is bound (the
    -- predicate of a noun phrase is stated there)
    let inner ← match cl with
      | some cl => clauseTm c ((b.name, b.ty) :: sc) onVar lastRhs cl
      | none => pure .tt
    let px := Tm.and (holdsAt b.pred (.loc 0)) inner
    -- (`exactly one`: every `y` with `P y` is `x`; `P y` under one more binder)
    let body := if unique then
        Tm.and px (.all b.ty (.imp (shift 1 1 px) (.eq (.loc 0) (.loc 1))))
      else px
    pure (.ex b.ty body)
  | .countNP np mode k first => do
    -- (the vocabulary's modifier first, `with at least $2$ leaves`)
    let mut firstErr : Option Err := none
    if let some cl := first then
      let st0 ← get
      match ← tryCatch (Sum.inl <$> clauseTm c sc onVar lastRhs cl) fun e => do
          if e.code == E.prose || e.code == E.noun || e.code == E.unsupported || e.code == E.nounWords then
            set st0; pure (Sum.inr e)
          else throw e with
      | .inl t => return t
      | .inr e => firstErr := some e
    -- the noun phrase of one of the objects, in the singular (`ideals of $K$`: `ideal of $K$`;
    -- `one maximal ideal of $R$` is already)
    let V := (← get).vocab
    let head := np.takeWhile fun ch => match ch with
      | .w w => ![w!"of", w!"with", w!"in", w!"on", w!"at", w!"over", w!"to", w!"from", w!"satisfying"].contains w
      | .p 45 => true
      | _ => false
    -- (a noun with its complement, `ideals of $K$`: its last word in the singular)
    let byRule : Option (List Chunk) := match head.getLast? with
      | some (.w w) => (Grammar.DefForm.singular w).map fun w' => head.dropLast ++ [Chunk.w w'] ++ np.drop head.length
      | _ => none
    let bySet := (setOfElems V ([Chunk.w w!"set", Chunk.w w!"of"] ++ head)).map (· ++ np.drop head.length)
    let cands := if k ≤ 1 then [np] else byRule.toList ++ bySet.toList
    let st0 ← get
    let rec firstNP : List (List Chunk) → M BindInfo
      | [] => fail E.noun
      | [c] => do
        match ← pdeNoun c with
        | some [b] => pure b
        | _ => nounPhrase c sc
      | c :: rest => tryCatch (do
          match ← pdeNoun c with
          | some [b] => pure b
          | _ => nounPhrase c sc) fun _ => do set st0; firstNP rest
    -- (a noun phrase that is not the vocabulary's: the sentence is prose, or what stopped the
    -- modifier's reading)
    let b ← tryCatch (firstNP cands) fun e => do
      if let some e1 := firstErr then throw e1
      if e.code == E.noun || e.code == E.unsupported then fail E.prose else throw e
    -- `P y`, with `y` the innermost local (the predicate is stated under its binder)
    let px := holdsAt b.pred (.loc 0)
    -- (`P` of the `i`-th of `n` objects bound around it, the innermost `0`)
    let pAt (n i : Nat) : Tm := Tm.subst (.loc i) 0 (shift n 1 px)
    let conj (ts : List Tm) : Tm := match ts.reverse with
      | [] => .tt
      | t :: r => r.foldl (fun acc x => Tm.and x acc) t
    let disj (ts : List Tm) : Tm := match ts.reverse with
      | [] => .not .tt
      | t :: r => r.foldl (fun acc x => Tm.or x acc) t
    let pairs (n : Nat) : List (Nat × Nat) :=
      (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).map fun j => (i, j)
    let exs (n : Nat) (body : Tm) : Tm := (List.range n).foldl (fun t _ => Tm.ex b.ty t) body
    let alls (n : Nat) (body : Tm) : Tm := (List.range n).foldl (fun t _ => Tm.all b.ty t) body
    -- at least `k`: `k` distinct objects
    let atLeast (n : Nat) (extra : Tm) : Tm :=
      exs n (conj ((List.range n).map (pAt n) ++ (pairs n).map (fun (i, j) => Tm.not (.eq (.loc i) (.loc j))) ++ [extra]))
    match mode with
    | 1 => pure (atLeast k .tt)
    | 2 =>
      -- (none: `$x$ has no square root`)
      if k == 0 then return .not (exs 1 (pAt 1 0))
      -- at most `k`: among any `k+1` of them, two are the same
      let n := k + 1
      pure (alls n (.imp (conj ((List.range n).map (pAt n))) (disj ((pairs n).map fun (i, j) => Tm.eq (.loc i) (.loc j)))))
    | _ =>
      -- exactly `k`: at least `k`, and every one is one of them
      let every := Tm.all b.ty (.imp (pAt (k + 1) 0) (disj ((List.range k).map fun i => Tm.eq (.loc 0) (.loc (i + 1)))))
      pure (atLeast k every)
  | .existsNPs nps cls => do
    -- the objects, each NP after the ones before it
    let mut bs : List BindInfo := []
    for np in nps do
      let outer := (bs.map fun b => (b.name, b.ty)).reverse ++ sc
      -- (a type without a letter, `there is no trivial group`: as after `there is a`)
      if nps.length == 1 && cls.isEmpty && np.all (fun ch => match ch with | .w _ | .p 45 => true | _ => false) then
        if let some b ← kindPhrase? np true then
          bs := bs ++ [b]
          continue
      match ← pdeNoun np with
      | some more => bs := bs ++ more
      | none =>
        -- a noun phrase that is not the vocabulary's makes the sentence prose
        let np := (kw [w!"a"] np <|> kw [w!"an"] np).getD np
        let b ← tryCatch (nounPhrase np outer) fun e =>
          if e.code == E.noun || e.code == E.unsupported then fail E.prose else throw e
        bs := bs ++ [b]
    let sc' := (bs.map fun b => (b.name, b.ty)).reverse ++ sc
    for cl in cls do checkDependence sc cl
    let ps ← clauseTms c sc' onVar lastRhs cls
    -- (the predicate of each object refers to the objects before it, stated where the
    -- object is bound)
    pure (bs.foldr (fun b acc => Tm.ex b.ty (match b.pred with
      | some q => .and (.app q (.loc 0)) acc
      | none => acc)) (Elab.conjAll ps))
  | .noneExist cl => do pure (.not (← clauseTm c sc onVar lastRhs cl))
  | .firstOf a b => do
    -- (the second reading where the first's noun phrase is not the vocabulary's)
    let st0 ← get
    tryCatch (clauseTm c sc onVar lastRhs a) fun e => do
      if !(e.code == E.prose || e.code == E.noun || e.code == E.unsupported || e.code == E.nounWords ||
          e.code == E.type || e.code == E.finding) then throw e
      set st0
      tryCatch (clauseTm c sc onVar lastRhs b) fun e' => do
        if e'.code == E.prose || e'.code == E.noun || e'.code == E.unsupported || e'.code == E.nounWords then throw e
        throw e'
  | .infinitelyMany np cl => do
    let b ← nounPhrase np sc
    if b.ty != .real then fail E.type
    let inner ← match cl with
      | some cl => do
        if b.name.isEmpty then fail E.unsupported
        clauseTm c ((b.name, b.ty) :: sc) onVar lastRhs cl
      | none => pure .tt
    -- the set of the numbers described is not finite (it has no number of elements)
    let set := Tm.lam .real .tt (.and (holdsAt b.pred (.loc 0)) inner)
    pure (.not (.ex .real (.app (.app (.prim .cardIs) (shift 1 0 set)) (.loc 0))))
  | .solutions kind e np => do
    -- the unknowns: the letters of the equation that nothing binds, in their order, each a
    -- number of the noun phrase (`positive integers`)
    let st ← get
    let unknowns := (freeIds 64 [] e).eraseDups.filter fun n => (Elab.lookupLocal sc n).isNone &&
      !(st.globs.zipIdx.any fun (g, i) => g.key == n && !g.family && Elab.visibleIn st i) && !constName n &&
      !st.vocab.symbols.any (·.sym == n)
    if unknowns.isEmpty then fail E.finding w!"an equation without unknowns: every letter of it is bound"
    -- (`e` and `i` alone are Euler's number and the imaginary unit elsewhere: as unknowns
    -- they would be read otherwise than written)
    if let some v := unknowns.find? (fun n => n == [101] || n == [105]) then
      fail E.finding (w!"the letter " ++ v ++ w!" as an unknown of an equation: name the unknowns (there are no integers $x,y$ with …)")
    let mut bs : List BindInfo := []
    for v in unknowns do
      let b ← nounPhrase (np ++ [.m [.id v]]) (scopeOf bs ++ sc)
      if b.name != v then fail E.unsupported
      bs := bs ++ [b]
    let (p, pty) ← Elab.term 100000 (scopeOf bs ++ sc) none e
    if pty != .prop then fail E.type
    match kind with
    | 2 =>
      -- infinitely many: the set of solutions, of points of `ℝⁿ`, is not finite
      if !(bs.all (·.ty == .real)) then fail E.type
      let k := bs.length
      let conds := bs.zipIdx.map fun (b, j) => shift (k - 1 - j) 0 (holdsAt b.pred (.loc 0))
      let body := conds.foldr (fun q acc => if q == .tt then acc else Tm.and q acc) p
      let set := bs.foldr (fun _ acc => Tm.lam .real .tt acc) body
      if k == 1 then
        pure (.not (.ex .real (.app (.app (.prim .cardIs) (shift 1 0 set)) (.loc 0))))
      else
        pure (.not (.app (.prim (.finiteN k)) set))
    | _ =>
      let ex := bs.foldr (fun b acc => Tm.ex b.ty (match b.pred with
        | some q => .and (.app q (.loc 0)) acc
        | none => acc)) p
      pure (if kind == 0 then .not ex else ex)
  | .both cls => do
    -- (`$f$ and $g$ agree on $A$`, `coincide on`: the relation of the two, by the modifier
    -- `agrees with $v$ on $v$` of the vocabulary, not a property of each)
    if let [.verb s1 ws o neg true, .verb s2 ws' o' _ true] := cls then
      let sameObj : Bool := match o, o' with
        | some (.id a), some (.id b) => a == b
        | _, _ => false
      if ws == ws' && sameObj && (ws == [w!"agree", w!"on"] || ws == [w!"coincide", w!"on"]) then
        if let some om := o then
          let x ← subjTerm sc s1
          Elab.ensureMaps x.2
          let V := (← get).vocab
          if let some md := V.mods.find? (fun (m : Modifier) => !m.prenominal && m.ty == x.2 &&
              m.phrase == [PItem.w w!"agrees", .w w!"with", .v, .w w!"on", .v]) then
            if let .lam gt _ (.lam at_ _ _) := md.pred then
              let (g, gty) ← term F sc none s2
              let (a, aty) ← term F sc none om
              let p := Notation.betaApply md.pred [← Elab.coerce g gty gt, ← Elab.coerce a aty at_, x.1]
              return (if neg then .not p else p)
    let ps ← cls.mapM (clauseTm c sc onVar lastRhs)
    pure (Elab.conjAll ps)
  | .iffC p q => do
    pure (.iff (← clauseTm c sc onVar lastRhs p) (← clauseTm c sc onVar lastRhs q))
  | .orC p q => do
    pure (.or (← clauseTm c sc onVar lastRhs p) (← clauseTm c sc onVar lastRhs q))
  | .xorC p q => do
    pure (.not (.iff (← clauseTm c sc onVar lastRhs p) (← clauseTm c sc onVar lastRhs q)))
  | .aliased ps cl => do
    -- `Q(\nu)` stands for `Q` in the clause
    let saved := (← get).aliases
    let keyed := ps.filterMap fun (al, nm) => match al with
      | .app h args => do
        let k ← Elab.symKey h
        let ks ← args.mapM Elab.symKey
        some (k, ks, nm)
      | _ => none
    modify fun st => { st with aliases := keyed ++ st.aliases }
    let p ← clauseTm c sc onVar lastRhs cl
    modify fun st => { st with aliases := saved }
    pure p
  | .forEveryNP cl np => do
    let b ← nounPhrase np sc
    if b.name.isEmpty then fail E.unsupported
    let p ← clauseTm c (scopeOf [b] ++ sc) onVar lastRhs cl
    pure (wrap [b] p)
  | .isA s np neg => do
    -- (the form after `is` of a verb of the article before `by` and a noun phrase: `$x$ is
    -- dominated by every positive integer`)
    if !(← get).verbs.isEmpty then
      if let some (pc, []) := Grammar.passiveOf s neg np then
        let st0 ← get
        let r ← tryCatch (some <$> verbClauseTm sc pc) fun e => do
          if e.code != E.prose then throw e
          set st0
          pure none
        if let some p := r then return p
    -- (a notion that the article defines, with `not`: `$h$ is not central`)
    let words? : Option (List Codes) := np.mapM fun c => match c with
      | .w w => some w
      | .p 45 => some w!"-"
      | _ => none
    if let some ws := words? then
      -- (or a noun that the article defines for such objects: `$B$ is a blob`)
      let ws := objNounName (← get).objNouns ws
      if (notionOf (← get) ws).isSome then
        let p ← notionApp (← subjTerm sc s) ws sc
        return (if neg then .not p else p)
    -- (`… is zero` of a number: the standard adjective)
    if (match np with | [.w z] => z == w!"zero" | _ => false) then
      let x ← subjTerm sc s
      if x.2 == Ty.real then
        let p ← adjectiveTmCore sc x.1 x.2 none [w!"zero"] none
        return (if neg then .not p else p)
    -- words with which no phrase of the vocabulary starts are prose
    unless knownStart (← get) np do fail E.prose
    let x ← subjTerm sc s
    -- (a plural after `are`, `$x$ and $y$ are binary words of length $3$`: the phrase in the
    -- singular, with its article, one plural word at a time)
    let singulars : List (List Chunk) := match np with
      | .w a :: _ =>
        if a == w!"a" || a == w!"an" then [] else
        (List.range np.length).filterMap fun i => match (np[i]? : Option Chunk) with
          | some (Chunk.w w) =>
            if w.length > 2 && w.getLast? == some 115 && w.dropLast.getLast? != some 115 then
              some (Chunk.w w!"a" :: np.set i (Chunk.w w.dropLast))
            else none
          | _ => none
      | _ => []
    -- (`with exactly $n-1$ edges`: `with $n-1$ edges`; `with more than $k$ edges`: `with at least
    -- $\lfloor k\rfloor+1$ edges`, `fewer than`: `at most $\lceil k\rceil-1$`, of a number of objects)
    let counts : List (List Chunk) := match np with
      | .w w :: .w e :: .m k :: rest =>
        if w == w!"with" && e == w!"exactly" then [[Chunk.w w, .m k] ++ rest] else []
      | .w w :: .w m :: .w t :: .m k :: rest =>
        if w != w!"with" || t != w!"than" then [] else
        if m == w!"more" then [[Chunk.w w, .w w!"at", .w w!"least", .m ([.cmd w!"lfloor"] ++ k ++ [.cmd w!"rfloor", .sym 43, .digit 1])] ++ rest]
        else if m == w!"fewer" || m == w!"less" then [[Chunk.w w, .w w!"at", .w w!"most", .m ([.cmd w!"lceil"] ++ k ++ [.cmd w!"rceil", .sym 45, .digit 1])] ++ rest]
        else []
      | _ => []
    let singulars := singulars ++ counts
    let st0 ← get
    -- (a numeral of which the phrase is not said as of a number, `$1$ is conjugate to $h$`: the
    -- element of the one type in force of whose elements it is said)
    if let .num _ := x.1 then
      if x.2 == Ty.real then
        let direct ← tryCatch (some <$> vocabPredicate sc x np) fun _ => do
          set st0
          pure none
        if direct.isNone then
          let mut found : List Tm := []
          for k in (← Elab.typesInForce) do
            let r ← tryCatch (do
                let t ← Elab.numeralAt x.1 k
                some <$> vocabPredicate sc (t, .tvar k) np) fun _ => do
              set st0
              pure none
            if let some p := r then found := found ++ [p]
          match found with
          | [p] => return (if neg then .not p else p)
          | [] => set st0
          | _ => fail E.finding (w!"this numeral is an element of several types that are bound here, and the words are said of the elements of more than one of them: say of which it is one (the neutral element $e$ of $G$)")
    -- (what is said of a type is said of its structure, where the vocabulary has the words
    -- for one: `$G$ is infinite` is the class `Infinite G`; the words about a set of its
    -- elements are for its subsets)
    if let ((.lam (.tvar _) .tt .tt, .fn (.tvar _) .prop), some ws) := (x, chunkKey np) then
      if let some f ← kindOpenOf x ws then fail E.finding f
      let st1 ← get
      let r ← tryCatch (kindProperty x ws) fun _ => pure none
      if let some p := r then return (if neg then .not p else p)
      set st1
    -- words that are not the vocabulary's are prose
    let p ← tryCatch (vocabPredicate sc x np) fun e => do
      let mut res : Option Tm := none
      for np' in singulars do
        if res.isNone then
          set st0
          res ← tryCatch (some <$> vocabPredicate sc x np') fun _ => pure none
      -- (`$A$ has determinant zero`, `with trace $0$`: the value of a notion of the subject,
      -- `the determinant of $A$ is zero`, where no modifier has the words)
      if res.isNone then
        let valueOf : Option (MT × Option MT) := match np with
          | .w w :: rest =>
            if w != w!"with" then none else
            let ws := rest.dropLast
            if ws.isEmpty || ws.length > 3 || !(ws.all fun ch => match ch with | .w _ => true | _ => false) then none else
            let the := MT.app (.id w!"@the") (ws.filterMap (fun ch => match ch with | .w t => some (MT.text t) | _ => none) ++ [.text w!"of", s])
            match rest.getLast? with
            | some (.w z) => if z == w!"zero" then some (the, none) else none
            | some (.m k) => (Math.parseFormula k).map fun v => (the, some v)
            | _ => none
          | _ => none
        if let some (the, v) := valueOf then
          set st0
          res ← tryCatch (some <$> match v with
              | some v => prop sc none (.chain the [(.eq, v)])
              | none => do
                let t ← Elab.term 100000 sc none the
                if t.2 != Ty.real then fail E.type
                adjectiveTmCore sc t.1 t.2 none [w!"zero"] none) fun _ => pure none
      -- (`$X$ is not Hausdorff`: a class of types, where no adjective of sets has the word)
      if res.isNone then
        -- (a formula of the phrase is a word of it: `$X$ is $\sigma$-compact`, `$A$ is a
        -- $C^*$-algebra`)
        if let some ws := chunkKey np then
          set st0
          res ← kindProperty x ws
          -- (`If $R$ is an integral domain, …` about a type bound before: the noun comes
          -- here without its article)
          if res.isNone && !(ws.head?.any fun w => w == w!"a" || w == w!"an") then
            set st0
            res ← kindProperty x (w!"a" :: ws)
      -- (`$G$ is isomorphic to $H$`: a relation of two types)
      if res.isNone then
        set st0
        res ← kindRelation sc x np
      match res with
      | some p => pure p
      | none =>
        if !singulars.isEmpty then set st0
        if e.code == E.noun || e.code == E.unsupported then fail E.prose e.detail else throw e
    pure (if neg then .not p else p)
  | .everyIs np names disj => do
    -- (the noun's complement may be a variable of the scope: `every subgroup of $G$`; a noun
    -- of types without a letter, `every boolean ring`: every type with its classes)
    let b ← match ← kindPhrase? np true with
      | some b => pure b
      | none => nounPhrase np sc
    -- (`every subgroup of $G$`: the object has no name, but the scope needs one)
    let b := if b.name.isEmpty then { b with name := w!"\\everyobj" } else b
    if let some ts := complementOf np then
      modify fun st => { st with complements := (st.curEnv, b.name, ts) :: st.complements.filter (·.2.1 != b.name) }
    let st1 ← get
    for n in names do
      if (notionOf st1 n).isNone then realOfReal b.ty n
    -- (what is said of a type is said of it as the set of its elements, or as the type)
    let x : Tm × Ty := match b.ty with
      | .kind k => (.lam (.tvar k) .tt .tt, .fn (.tvar k) .prop)
      | _ => (.loc 0, b.ty)
    -- (notions of the article; or adjectives and nouns of the vocabulary, `Every cyclic group
    -- $G$ is abelian`)
    let ps ← tryCatch (names.mapM fun nm => notionApp x nm ((b.name, b.ty) :: sc)) fun e => do
      set st1
      tryCatch (names.mapM fun nm =>
          tryCatch (vocabPredicate ((b.name, b.ty) :: sc) x (nameChunks nm)) fun e' => do
            match ← kindProperty x nm with
            | some p => pure p
            | none => throw e')
        fun _ => throw e
    pure (wrap [b] (if disj then disjAll ps else conjAll ps))
  | .everyMod np md => do
    let b ← nounPhrase np sc
    let b := if b.name.isEmpty then { b with name := w!"\\everyobj" } else b
    if let some ts := complementOf np then
      modify fun st => { st with complements := (st.curEnv, b.name, ts) :: st.complements.filter (·.2.1 != b.name) }
    let p ← vocabPredicate ((b.name, b.ty) :: sc) (.loc 0, b.ty) md
    pure (wrap [b] p)
  | .iff p q => do pure (.iff (← prop sc none p) (← prop sc none q))
  | .compare l r rr => do relTm r (← term F sc none l) (← term F sc none rr)
  | .adjectives s adjs => do
    -- `$h_t(u,\cdot)$`: the function of the placeholder
    let isDot (a : MT) : Bool := match a with | .id n => n == w!"\\cdot" | _ => false
    let monoOf (a : List Codes) : Option Mono :=
      if a == [w!"nondecreasing"] || a == [w!"non", w!"decreasing"] then some .nondecreasing
      else if a == [w!"nonincreasing"] || a == [w!"non", w!"increasing"] then some .nonincreasing
      else if a == [w!"strictly", w!"increasing"] then some .increasing
      else if a == [w!"strictly", w!"decreasing"] then some .decreasing
      else none
    match s with
    | .app g args =>
      if args.any isDot then
        -- monotone on a domain: the map of the placeholder
        let x : Codes := w!"\\@dotvar"
        let body := MT.app g (args.map fun a => if isDot a then MT.id x else a)
        let ps ← adjs.mapM fun (a, on) => do
          let some mono := monoOf a | fail E.unsupported
          let some d := on | fail E.unsupported
          monoTm sc (.conj [.mapsto (.id x) body, .chain (.id x) [(.mem, d)]]) mono
        return conjAll ps
      else pure ()
    -- `the map $\theta\mapsto e$ is continuous on $[0,1]$`: a real function of `θ` on the
    -- domain, whose values there are defined
    | .mapsto (.id v) body =>
      if adjs.all (fun (_, on) => on.isSome) then
        let ps ← adjs.mapM fun (a, on) => do
          let some d := on | fail E.unsupported
          let (_, pd) ← domainOf true d sc
          let (fn, _) ← Elab.lam F sc (.id v) [.real] (some .real) body
          let fn := onDomain pd fn
          adjectiveTm sc fn (.fn .real .real) (some (pd.getD (.lam .real .tt .tt))) a on
        return conjAll ps
      -- (without a domain, `the function $x\mapsto e^x$ is strictly increasing`: on the line)
      else if adjs.all (fun (_, on) => on.isNone) then
        let (fn, _) ← Elab.lam F sc (.id v) [.real] (some .real) body
        let ps ← adjs.mapM fun (a, _) => adjectiveTm sc fn (.fn .real .real) (some (.lam .real .tt .tt)) a none
        return conjAll ps
      else pure ()
    | _ => pure ()
    let (t, ty) ← subjTerm sc s
    -- a function's domain is the one its definition states
    -- (a variable of the sentence comes before a definition of the article with its letter)
    let defDom : Option Tm ← match Elab.symKey s with
      | some k => do
        if (Elab.lookupLocal sc k).isSome then sigDomain sc k else
        match ← lookupGlob k with
        | some (i, g) =>
          -- (a definition with parameters, `h(t)\coloneqq k(t)+t` of a function `k` of the
          -- result, is the subject at them, `h(k)`: the domain of the argument after them)
          let rec spine : Nat → Tm → Option (List Tm)
            | 0, _ => none
            | _ + 1, .glob j | _ + 1, .globAt j _ => if j == i then some [] else none
            | f + 1, .guard _ e => spine f e
            | f + 1, .app g a => (spine f g).map (· ++ [a])
            | _, _ => none
          match spine 64 t with
          | some (a0 :: as) =>
            -- (the domain of the argument after them is written where that argument itself is
            -- `loc 0`: as a predicate of the scope, it is applied to its own variable)
            let rest := (a0 :: as).foldl (fun ds a => Elab.domsAfter a (ds.drop 1)) g.doms
            let rec peel : Nat → Ty → Ty
              | 0, ty => ty
              | n + 1, .fn _ ty => peel n ty
              | _, ty => ty
            match (rest.head?).join, peel (as.length + 1) g.ty with
            | some p, .fn aty _ => pure (some (.lam aty .tt (Elab.applyPred p (.loc 0))))
            | _, _ => pure none
          | _ => pure (g.doms.head?).join
        | none => sigDomain sc k
      | none => pure none
    let defCod : Option Tm ← match Elab.symKey s with
      | some k => do
        if (Elab.lookupLocal sc k).isSome then sigCodomain sc k else
        match ← lookupGlob k with
        | some _ => pure none
        | none => sigCodomain sc k
      | none => pure none
    -- (an infinite sequence, `$(a_n)$ is increasing`: a property of its terms)
    let stS ← get
    let seqKey : Option Codes := match s with
      | .id k | .sub (.id k) _ =>
        if stS.infSeqs.any (fun (e, n) => n == k && (e == stS.curEnv || stS.curProved == some e)) &&
          (Elab.lookupLocal sc k).isSome then some k else none
      | _ => none
    let seqKey := match seqKey, t with
      | none, .lam .real .tt (.cases (.app (.prim .isNat) (.loc 0)) _ (.num 0)) => some []
      | k, _ => k
    -- (of a type that a sentence binds, `$X$ is connected`, where the words are not said of the
    -- set of its elements: properties of its structure)
    let ofType (e : Err) : M Tm := do
      let (.lam (.tvar _) .tt .tt, .fn (.tvar _) .prop) := (t, ty) | throw e
      if !adjs.all (fun (_, on) => on.isNone) then throw e
      let ps ← adjs.mapM fun (a, _) => kindProperty (t, ty) a
      if ps.all (·.isSome) then pure (conjAll (ps.filterMap id)) else throw e
    let stAdj ← get
    -- (what is said of a type is said of its structure, where the vocabulary has the words
    -- for one: `$G$ is finite` is the class `Finite G`, and the words about a set of its
    -- elements, `$H$ is finite`, are for its subsets)
    let typeFirst : Option Tm ← (do
      let (.lam (.tvar _) .tt .tt, .fn (.tvar _) .prop) := (t, ty) | return none
      tryCatch (some <$> ofType ⟨E.type, []⟩) fun _ => do
        set stAdj
        pure none)
    if let some p := typeFirst then return p
    tryCatch (do
    let ps ← adjs.mapM fun (a, on) =>
      match seqKey, on, (if ty == .fn .real .real then seqAdjective t a else none) with
      | some _, none, some p => pure p
      | _, _, _ => do
      -- a word that the article defines for objects of this kind is the article's notion (`A
      -- real number $x$ is called positive if $x>5$`: `$3$ is positive` says `3>5`); for an
      -- object of another kind, the word is as it stands
      let own : Option Tm ← (do
        let st0 ← get
        if on.isSome || (notionOf st0 a).isNone then return none
        tryCatch (some <$> notionApp (t, ty) a sc) fun e => do
          set st0
          if e.code == E.finding then throw e else pure none)
      if let some p := own then return p
      -- the standard adjectives, else the vocabulary's (`even` of an integer)
      tryCatch (adjectiveTm sc t ty defDom a on defCod) fun e =>
        -- (`$f$ is injective on $A$`: the vocabulary's modifier `injective on $v$`, of the
        -- set that follows `on`)
        let viaOn : M Tm := do
          let some o := on | throw e
          Elab.ensureMaps ty
          Elab.ensureSetOf ty
          let ph : Phrase := (a.map PItem.w) ++ [PItem.w w!"on", PItem.v]
          let ms := (← get).vocab.mods.filter fun m => !m.prenominal && m.ty == ty && m.phrase == ph
          let [m] := ms | throw e
          let some (_, st) := (Notation.slotTys 1 m.pred).head?.map (fun st => ((), st)) | throw e
          let arg ← slotArg (← term F sc none o) st
          pure (Notation.betaApply m.pred [arg, t])
        tryCatch (if on.isSome then viaOn else vocabPredicate sc (t, ty) (nameChunks a)) fun e' =>
          if e'.code == E.ambiguous || e'.code == E.finding then throw e' else throw e
    pure (conjAll ps)) fun e => do
      if e.code == E.ambiguous || e.code == E.finding then throw e
      set stAdj
      ofType e
  | .extremumOf isMax value f s at_ rels => do
    let fm ← match f with
      | some fm => pure fm
      | none => match (← get).lastExtremum with
        | some fm => pure fm
        | none => fail E.referent
    let st ← subjectTm sc s
    let (core, ty, _) ← extremumTm sc isMax fm value st
    let s' ← coerce st.1 st.2 ty
    let atP ← match at_ with
      | some a => do pure [← prop sc (some (s', ty)) a]
      | none => pure []
    let extra ← rels.mapM fun r => match r with
      | .has m => prop sc (some (s', ty)) m
      | .pred ph o => predicate sc (s', ty) ph o
    modify fun st' => { st' with
      extrema := st'.extrema ++ [(c.ctx.env, ⟨isMax, fm, value⟩)], subject := some (s', ty),
      lastExtremum := some fm }
    pure (conjAll (core :: atP ++ extra))
  | .increasing maps => do
    let mut parts := []
    let mut infos := []
    for m in maps do
      match m with
      | .mapsto (.id v) body => do
        let some b := (← get).envBinders.find? (·.name == v) | fail E.free v
        let (fn, _) ← Elab.lam F sc (.id v) [b.ty] (some .real) body
        let fn := onDomain b.pred fn
        let fxx : Tm := .app (shift 2 0 fn) (.loc 1)
        let fyy : Tm := .app (shift 2 0 fn) (.loc 0)
        let ltA : Tm ← if (← Elab.intervalOf b.ty).isSome then
            pure (Tm.lt (← coerce (.loc 1) b.ty .real) (← coerce (.loc 0) b.ty .real))
          else pure (Tm.lt (.loc 1) (.loc 0))
        parts := parts ++ [Tm.all b.ty (.all b.ty (Tm.mkImp (holdsAt b.pred (.loc 1))
          (Tm.mkImp (holdsAt b.pred (.loc 0)) (.imp ltA (.lt fxx fyy)))))]
        infos := infos ++ [(v, body)]
      | _ => fail E.unsupported
    modify fun st => { st with lastMaps := infos }
    pure (conjAll parts)
  | .forCond f cond => do
    let before : List BindInfo := (sc.map fun (n, t) => (⟨n, t, none⟩ : BindInfo)).reverse
    let bs ← tryCatch (binderInfosRaw (.ifCond cond) before) fun _ => pure []
    if bs.isEmpty then
      pure (Tm.imp (← prop sc none cond) (← prop sc none f))
    else
      pure (wrap bs (← prop (scopeOf bs ++ sc) none f))
  | .monoFns fs d mono => do
    -- each function, applied to a fresh variable of the domain
    let x : Codes := w!"\\@monovar"
    let parts ← fs.mapM fun f =>
      -- (`$h_t(u,\cdot)$`: the placeholder is the variable)
      let body := match f with
        | .app g args =>
          let isDot (a : MT) : Bool := match a with | .id n => n == w!"\\cdot" | _ => false
          if args.any isDot then MT.app g (args.map fun a => if isDot a then MT.id x else a)
          else MT.app f [MT.id x]
        | _ => .app f [.id x]
      monoTm sc (.conj [.mapsto (.id x) body, .chain (.id x) [(.mem, d)]]) mono
    pure (conjAll parts)
  | _ => fail E.unsupported

/-- Several clauses in the same scope (structural, so that the kernel evaluates it). -/
def clauseTms (c : SentCtx) (sc : Scope) (onVar : Option BindInfo) (lastRhs : Option MT) :
    List Clause → M (List Tm)
  | [] => pure []
  | cl :: rest => do
    let p ← clauseTm c sc onVar lastRhs cl
    pure (p :: (← clauseTms c sc onVar lastRhs rest))
end

/-- `for $v\in D$, the k-th ranges over $B$`: the image of `D` under the `k`-th map
of the preceding sentence is `B`. -/
def rangesTm (sc : Scope) (k : Nat) (bind : BindInfo) (target : MT) : M Tm := do
  let some (v, body) := (← get).lastMaps[k]? | fail E.referent
  if v != bind.name then fail E.referent v
  let (fn, _) ← Elab.lam F sc (.id v) [bind.ty] (some .real) body
  let fn := onDomain bind.pred fn
  let fv : Tm := .app (shift 1 0 fn) (.loc 0)
  let inner ← Elab.term.member F ((v, bind.ty) :: sc) (fv, .real) target
  let into := Tm.all bind.ty (Tm.mkImp (holdsAt bind.pred (.loc 0)) inner)
  let inB ← Elab.term.member F ((w!"", .real) :: sc) (.loc 0, .real) target
  let onto := Tm.all .real (.imp inB (.ex bind.ty (Tm.mkAnd (holdsAt bind.pred (.loc 0))
    (.eq (.app (shift 2 0 fn) (.loc 0)) (.loc 1)))))
  pure (.and into onto)

def rhsOf : Clause → Option MT
  | .fact (.chain _ rs) | .scoped (.chain _ rs) _ _ _ => rs.getLast?.map (·.2)
  | _ => none

def citesOf (cl : CClause) : List Codes := cl.cites

/-- Does the local `j` occur in the term? -/
def usesLoc (j : Nat) (t : Tm) : Bool := Tm.subst (.num 0) j t != Tm.subst (.num 1) j t

/-- `t`, written in another scope: its local `k` becomes the term `targets[k]` of that
scope, all at once (`targets` covers the scope of `t`). `none` if `t` uses a local that
has no target. -/
def relocate (targets : List (Option Tm)) (t : Tm) : Option Tm :=
  let n := targets.length
  -- at step `k` the locals `k, …, n-1` of `t` are `0, …, n-1-k`, and what has been put
  -- in lies above them: it comes down by one with each later step
  targets.zipIdx.foldl (fun acc (tgt, k) => acc.bind fun t =>
    match tgt with
    | some s => some (Tm.subst (shift (n - 1 - k) 0 s) 0 t)
    | none => if usesLoc 0 t then none else some (Tm.subst (.num 0) 0 t)) (some t)

/-- `the statement holds for $E$`, in the proof of a result: the clauses of the statement,
for the variable of the induction (`We argue by induction on $n$.`; without that
sentence, `E` is the variable itself). The variable is one that the result introduces,
and no other variable of the result may depend on it: the statement is then a statement
about it. -/
def stmtInst (c : SentCtx) (e : MT) (var : Option Codes := none) : M Clause := do
  if c.ctx.kind != .proof then fail E.prose
  let st ← get
  let rbs := (st.resultBinders.lookup c.target).getD []
  let some (some stmt) := st.resultStmts.lookup c.target
    | fail E.finding w!"`the statement` needs a statement about the variables of the result: state the claims of the result without binders of their own inside a clause, and without `the minimum` or `the maximum` as their topic"
  if stmt.isEmpty then fail E.prose
  let named : Option Codes := var <|> match st.inductionVar with
    | some (env, n) => if env == c.ctx.env then some n else none
    | none => none
  let v ← match named, e with
    | some n, _ => pure n
    | none, .id n =>
      if rbs.any (·.name == n) then pure n
      else fail E.finding w!"the statement for a value of which variable? Say so before (We argue by induction on $n$.); the variable is one that the result introduces (Let $n$ be a positive integer. Then …)"
    | none, _ => fail E.finding w!"the statement for a value of which variable? Say so before (We argue by induction on $n$.)"
  let some iv := rbs.findIdx? (·.name == v)
    | fail E.finding w!"an induction on a variable that the result does not introduce: introduce it in the result (Let $n$ be a positive integer. Then …), so that the statement is a statement about it"
  -- (a later variable of the result whose domain uses the variable)
  if (rbs.zipIdx.any fun (b, i) => i > iv && (match b.pred with
      | some p => usesLoc (i - 1 - iv) p
      | none => false)) then
    fail E.finding w!"another variable of the result depends on the variable of the induction: the statement for another value of it is not determined; write the hypothesis out (Assume that $…$.)"
  let hyps := (((st.resultHyps.lookup c.target).getD []).filter fun h =>
    h.item == 0 && !h.contra && (clauseMaths h.clause).any fun m => (freeIds 64 [] m ++ subKeys 64 m).contains v).map (·.clause)
  pure (.inst v e hyps stmt)

/-- A clause with `the statement holds for …` given its clauses. -/
def expandStmt (c : SentCtx) : Clause → M Clause
  | .stmtAt e => stmtInst c e
  | .under b (.stmtAt e) => do pure (.under b (← stmtInst c e))
  -- `for all smaller values`: for every `m<n`, with a name `m` that no article uses
  | .stmtBelow named => do
    let st ← get
    let ind : Option Codes := match st.inductionVar with
      | some (env, n) => if env == c.ctx.env then some n else none
      | none => none
    let n ← match ind, named with
      | some n, some v => if v == n then pure n else
          fail E.finding (w!"the induction is on " ++ n ++ w!": the statement for smaller values of another variable is not its hypothesis; write it out (Assume that $…$ for all $m<" ++ n ++ w!"$.)")
      | some n, none => pure n
      | none, some v => pure v
      | none, none => fail E.finding w!"smaller values of which variable? Say so before (We argue by induction on $n$.), or name it (for all smaller values of $n$)"
    let m := n ++ w!"@below"
    pure (.under (.every [m] (.ival (.neg (.id w!"\\infty")) (.id n) true true)) (← stmtInst c (.id m) (some n)))
  | cl => pure cl

/-- A definition made under hypotheses (`Assume that $x\ne0$. Set $y\coloneqq\frac1x$.`)
is made for the values of its variables for which the hypotheses can hold: that becomes
part of the domain of its last parameter. So the definition is well defined if its formula
is meaningful there (`∀ x, x ≠ 0 → x ≠ 0`), and each use of it asks for it.

* A hypothesis that speaks only about the variables of the definition is taken as it is.
* A hypothesis that also speaks about other variables of the result or proof (`Assume
  that $xz\ne0$.` says something about `x` and about `z`, and `\frac1x` uses `x` alone)
  is taken as what it says about the definition's variables: that there are such other
  variables, in their domains and with the hypotheses about them alone (`∃ z, xz ≠ 0`).
  The definition does not become a function of `z`.

A hypothesis that is left out only makes the domain larger: the definition then has to
be meaningful on more values, never on fewer. -/
def defsUnderHyps (c : SentCtx) (ds : List Nat) : M Unit := do
  if c.ctx.kind == .text then return
  for i in ds do
    let st ← get
    let some all := st.telescopes.lookup i | continue
    let some g := st.globs[i]? | continue
    let some v := st.values[i]? | continue
    let names := all.map (·.name)
    let envNames := st.envBinders.map (·.name)
    -- the variables of the result or proof that a hypothesis in force speaks about
    let about (h : Hyp) : List Codes :=
      (((clauseMaths h.clause).flatMap fun m => freeIds 64 [] m ++ subKeys 64 m).filter envNames.contains).eraseDups
    -- about parameters of the definition only
    let own := st.envHyps.filter fun h => !(about h).isEmpty && (about h).all names.contains
    -- about parameters and other variables
    let mixed := st.envHyps.filter fun h => (about h).any names.contains && !(about h).all names.contains
    -- the other variables, and those that their domains use (`c\in[0,n]` brings `n`)
    let bs := st.envBinders
    let needs (b : BindInfo) (j : Nat) : List Codes := match b.pred with
      | some p => (List.range j).filterMap fun m =>
          if usesLoc (m + 1) p then (bs[j - 1 - m]?).map (·.name) else none
      | none => []
    let rec close : Nat → List Codes → List Codes
      | 0, e => e
      | f + 1, e =>
        let more := (((bs.zipIdx.filter fun (b, _) => e.contains b.name).flatMap fun (b, j) => needs b j).filter
          fun n => !names.contains n && !e.contains n).eraseDups
        if more.isEmpty then e else close f (e ++ more)
    let others := close bs.length ((mixed.flatMap about).filter fun n => !names.contains n).eraseDups
    let otherBinds := bs.filter fun b => others.contains b.name
    -- about those other variables alone
    let side := if mixed.isEmpty then [] else
      st.envHyps.filter fun h => !(about h).isEmpty && (about h).all others.contains
    if own.isEmpty && mixed.isEmpty then continue
    let sc := scopeOf all
    let ps ← own.mapM fun h => clauseTm c sc none none h.clause
    -- `∃ z, …`: the other variables, their domains, and the hypotheses
    let proj : List Tm ← if mixed.isEmpty then pure [] else do
      let inner := all ++ otherBinds
      let scE := scopeOf inner
      let qs ← (side ++ mixed).mapM fun h => clauseTm c scE none none h.clause
      -- where a variable is in the scope of the `∃`s
      let place (n : Codes) : Option Tm :=
        (inner.findIdx? (·.name == n)).map fun q => Tm.loc (inner.length - 1 - q)
      -- the domain of each, written there (it was written where the variable and the
      -- variables before it are bound)
      let doms := bs.zipIdx.filterMap fun (b, j) =>
        if !others.contains b.name then none else do
          let p ← b.pred
          let self ← place b.name
          let p' ← relocate ((List.range (j + 1)).map fun m => (bs[j - m]?).bind fun b' => place b'.name) p
          some (Tm.app p' self)
      pure [otherBinds.foldr (fun b acc => Tm.ex b.ty acc) (Elab.conjAll (doms ++ qs))]
    let hyp := Elab.conjAll (ps ++ proj)
    -- the domain of the last parameter, in the value and among the domains of the arguments
    let rec under : Nat → Tm → Tm
      | 0, t => t
      | 1, .lam t d b => .lam t (Tm.mkAnd d hyp) b
      | k + 1, .lam t d b => .lam t d (under k b)
      | _, t => t
    let some last := all.getLast? | continue
    let dom : Tm := match last.pred with
      | some p => .lam last.ty .tt (.and (.app (shift 1 0 p) (.loc 0)) (shift 1 1 hyp))
      | none => .lam last.ty .tt (shift 1 1 hyp)
    let doms := g.doms.take (all.length - 1) ++ [some dom] ++ g.doms.drop all.length
    set { st with
      globs := st.globs.set i { g with doms := doms },
      values := st.values.set i (under all.length v) }

/-- A later clause of the sentence has its own hypothesis (`If $φ$, A, and if $ψ$, B`). -/
def laterIfC (cls : List CClause) : Bool :=
  (cls.drop 1).any fun cl => match cl.clause with | .ifThen .. | .ifClause .. => true | _ => false

/-- The claims of one sentence. `exactly one` takes the following clauses into its scope. -/
def claimSentenceCore (c : SentCtx) (topic : Topic) (binds : List Bind) (cls : List CClause)
    (builtKept : List Codes := []) : M (List Nat) := do
  modify fun st => { st with topic := if topic == .none then st.topic else topic }
  -- (`Hence the statement holds for $n+1$.`)
  let cls ← cls.mapM fun cl => do pure { cl with clause := ← expandStmt c cl.clause }
  -- `If CLAUSE, then A and B`: the hypothesis that the grammar read with the first clause is
  -- one of every later clause too, unless a later clause has its own (as for a hypothesis
  -- written as a binder below)
  let cls := match cls with
    | first :: rest =>
      if laterIfC cls then cls else
      match first.clause with
      | .ifClause h _ => first :: rest.map fun cl => { cl with clause := Clause.ifClause h cl.clause }
      | .ifThen φ _ => first :: rest.map fun cl => { cl with clause := Clause.ifThen φ cl.clause }
      | _ => cls
    | [] => []
  -- `If $φ$, …` about variables that are already bound (by the result or a fixed
  -- variable) is a hypothesis: of the first clause when a later clause has its own,
  -- otherwise of every clause
  let st0 ← get
  let known := st0.envBinders.map (·.name) ++ (st0.fixedAt c.ctx.sec).map (·.name)
  -- (also about the variables of the sentence's binders before it: `For every real $x$,
  -- if $x>0$, then …`)
  let isHyp (known : List Codes) (b : Bind) : Bool := match b with
    | .ifCond φ =>
      -- (a variable bound by the result or the sentence hides a definition of the article
      -- with its name)
      let ids := dropBoundIndices st0 φ (freeIds 64 [] φ)
      let definedHere := fun n => st0.globs.zipIdx.any fun (g, i) =>
        g.key == n && !g.family && Elab.visibleIn st0 i
      let fr := (ids.filter fun n => (known.contains n || !definedHere n) && !constName n && !st0.vocab.symbols.any (·.sym == n) && !st0.vocab.methods.any (·.op == .fn n)).eraseDups
      let fr := seqFree st0 [] φ fr
      -- (the sequences and families of the scope whose terms the condition is about, `If
      -- $a_n\to0$, …`: the condition names no other letter)
      let fr := (fr ++ subBaseVars st0 [] φ).eraseDups
      -- (`U_1` of a known `U` is a term of that sequence)
      let fr := fr.map fun n =>
        let base := n.takeWhile (· != 95)
        if base.length + 1 < n.length && known.contains base && !known.contains n &&
            (n.drop (base.length + 1)).all (fun c => 48 ≤ c && c ≤ 57) then base else n
      -- A condition can refer only to a visible definition, e.g. after Set r := x².
      (!fr.isEmpty || ids.any definedHere) && fr.all known.contains
    | _ => false
  let knownAt (k : Nat) : List Codes := known ++ bindNames st0 known (binds.take k)
  let hyps := binds.zipIdx.filterMap fun (b, k) => if isHyp (knownAt k) b then some b else none
  let binds := binds.zipIdx.filterMap fun (b, k) => if isHyp (knownAt k) b then none else some b
  -- `If $n$ is an even integer,`, `If $a$ and $b$ are positive,` about variables that are
  -- already bound (by the result, or by a binder before it): a hypothesis about them;
  -- otherwise binders
  -- (a name with a subscript whose base is bound, `lpha_X` of a natural transformation
  -- `lpha`, `subBaseVars`, is a term of it, not a new variable)
  let isKnown (known : List Codes) (m : MT) (v : Codes) : Bool :=
    known.contains v || (subBaseVars st0 [] m).any known.contains
  let hypNoun (known : List Codes) (b : Bind) : Option Clause := match b with
    -- (`If $p$ is a prime with $p>3$` about a `p` bound before: both)
    | .noun np =>
      let withForm : Option Clause := match np.reverse with
        | .m φ :: .w w :: .m ts :: rest =>
          if w != w!"with" then none else do
          let m ← Math.parseFormula ts
          let v ← Elab.symKey m
          let c ← Math.parseFormula φ
          if isKnown known m v then some (Clause.both [Clause.isA m rest.reverse false, .fact c]) else none
        | _ => none
      if withForm.isSome then withForm else
      match np.reverse with
      | .m ts :: rest =>
        -- (a sequence `x_1,\ldots,x_n` of the result: each of its terms)
        match Grammar.seqVars ts with
        | some (x, _, _, _) => if known.contains x then Grammar.seqEach ts rest.reverse else none
        | none => do
          let m ← Math.parseFormula ts
          let v ← Elab.symKey m
          if isKnown known m v then some (Clause.isA m rest.reverse false) else none
      | _ => none
    | .ifCond φ => some (.fact φ)
    | _ => none
  let asHyp (known : List Codes) (b : Bind) : Option Clause := match b with
    | .hyp (.many bs) => do
      let cs ← bs.mapM (hypNoun known)
      -- (a condition alone is not a binder written as a hypothesis)
      if cs.all (fun c => match c with | .fact _ => true | _ => false) then none else
      some (.both cs)
    | .hyp b => hypNoun known b
    | _ => none
  let (hypCls, keep) := binds.zipIdx.foldl (fun (hs, ks) (b, k) =>
      match asHyp (known ++ bindNames st0 known (binds.take k)) b with
      | some h => (hs ++ [h], ks)
      | none => (hs, ks ++ [b])) (([] : List Clause), ([] : List Bind))
  let binds := keep
  -- (`If $x>0$, then A, and if $x<0$, then B.` with `x` not bound before: the first `If`
  -- binds `x` with its condition, and the second would be read under it, about no `x` at
  -- all. The sentence does not say that: `x` is bound first, or the two are two sentences)
  for b in binds do
    if let .ifCond φ := b then
      if laterIfC cls then
        let vs := (freeIds 64 [] φ).filter fun n => !known.contains n
        let later := (cls.drop 1).flatMap fun cl => match cl.clause with
          | .ifThen ψ _ => freeIds 64 [] ψ
          | .ifClause h _ => (clauseMaths h).flatMap (freeIds 64 [])
          | _ => []
        if let some v := vs.find? later.contains then
          fail E.finding (w!"the first `If` binds $" ++ v ++ w!"$ with its condition, and a later `if` of the sentence is about $" ++ v ++
            w!"$ too: it would be read under the first condition. Bind $" ++ v ++ w!"$ before (Let $" ++ v ++ w!"$ be …), or write two sentences")
  let cls := hypCls.foldr (fun h acc =>
    if laterIfC cls then match acc with
      | cl :: rest => { cl with clause := Clause.ifClause h cl.clause } :: rest
      | [] => []
    else acc.map fun cl => { cl with clause := Clause.ifClause h cl.clause }) cls
  let laterIf := (cls.drop 1).any fun cl => match cl.clause with | .ifThen .. => true | _ => false
  let cls := hyps.foldr (fun h acc => match h with
    | .ifCond φ =>
      if laterIf then match acc with
        | cl :: rest => { cl with clause := Clause.ifThen φ cl.clause } :: rest
        | [] => []
      else acc.map fun cl => { cl with clause := Clause.ifThen φ cl.clause }
    | _ => acc) cls
  -- the hypotheses of the result or proof (`Assume that …`, the heading of a case): every
  -- claim is made under them, the first hypothesis outermost
  let withOrigins : List CClause × List (List Nat) := match c.ctx.kind with
    | .text => (cls, [])
    | .result _ =>
      -- (in a result, a hypothesis about variables that the claim does not use, nor the
      -- hypotheses about them, is not one of its hypotheses, as the condition of a binder that
      -- the claim does not use: `Let $g$ be continuous on $[c,d]$ and differentiable on $(c,d)$.
      -- … Let $h$ be differentiable at $x_0$. Then $h$ is continuous at $x_0$.`)
      let envNames := st0.envBinders.map (·.name)
      let about (h : Hyp) : List Codes := hypAbout envNames h
      let touches (used : List Codes) (h : Hyp) : Bool :=
        h.heading || h.contra || (about h).isEmpty || (about h).any used.contains
      let rec close : Nat → List Codes → List Codes
        | 0, u => u
        | f + 1, u =>
          let u1 := (usedBinders st0.envBinders u (hasElement st0) (opened := st0.openBinders)).map (·.name)
          let u2 := (u1 ++ (st0.envHyps.filter (touches u1)).flatMap about).eraseDups
          if u2.length == u.length then u2 else close f u2
      -- (the conditions of the sentence's binders are part of the claim: `Suppose that
      -- $h(0)=0$. Then for all $S\ge0$ and $I>0$ with $h(I)=0$, we have $S\ge0$.`)
      let bindFree := ((bindMaths binds).flatMap fun m => freeIds 64 [] m ++ subKeys 64 m).filter envNames.contains
      (cls.map fun cl =>
        let used := close (st0.envHyps.length + st0.envBinders.length + 1)
          ((clauseFree st0 [] cl ++ bindFree).filter envNames.contains).eraseDups
        let hs := st0.envHyps.filter (touches used)
        (hs.foldr (fun h cl =>
          { cl with clause := Clause.ifClause h.clause cl.clause }) cl, (hs.map (·.sent)).eraseDups)).unzip
    | _ => (st0.envHyps.foldr (fun h acc => acc.map fun cl =>
        { cl with clause := Clause.ifClause h.clause cl.clause }) cls,
        cls.map fun _ => (st0.envHyps.map (·.sent)).eraseDups)
  let cls := withOrigins.1
  let origins := withOrigins.2
  -- variables bound by the opening binders of the current result carry over to
  -- its later sentences (`For $w\in[0,1]$, … . In particular, … w …`), and a
  -- variable introduced in a proof (`Let $x\in A$.`) to the proof's later steps; the
  -- domains of the sentence's binders may use them (`If $x_1,\ldots,x_n$ are …`)
  let st ← get
  let inResult := match c.ctx.kind with | .result _ => true | _ => false
  let inScope := match c.ctx.kind with | .result _ | .proof => true | _ => false
  let envNames := st.envBinders.map (·.name)
  let bNames := bindNames st (if inScope then envNames else []) binds
  -- `On I,`: the sentence's single free variable ranges over I
  let onVar ← match binds.find? (fun b => match b with | .on _ => true | _ => false) with
    | some (.on d) => do
      let (_, p) ← domainOf true d
      let free := (cls.flatMap (fun cl => (clauseMaths cl.clause).flatMap (freeIds 64 bNames))).eraseDups
      let free := free.filter fun n => !(st.globs.zipIdx.any fun (g, i) => g.key == n && Elab.visibleIn st i)
      match free with
      | [v] => pure (some (⟨v, .real, p⟩ : BindInfo))
      | _ => fail E.free free.flatten
    | _ => pure none
  let isGlob (n : Codes) : Bool := st.globs.zipIdx.any fun (g, i) => g.key == n && !g.family && Elab.visibleIn st i
  let domEnv := if inScope then ((bindMaths binds).flatMap fun m => seqFree st bNames m (freeIds 64 bNames m)).filter
      fun n => envNames.contains n else []
  let usedEnv : List BindInfo := if inScope && !st.envBinders.isEmpty then
      let known := bNames ++ onVar.toList.map (·.name)
      let clBound := cls.flatMap fun cl => (cl.binds.flatMap fun b => match b with
        | .every vs _ => vs | _ => []) ++ (match cl.clause with
          | .scoped _ vs _ _ | .every vs _ _ => vs | _ => [])
      let free := (cls.flatMap (fun cl => clauseFree st (known ++ clBound) cl)).eraseDups
      -- a variable of the result shadows a definition of the same name
      let free := free.filter fun n => envNames.contains n || !isGlob n
      usedBinders st.envBinders (free ++ domEnv ++ builtKept) (hasElement st) st.openBinders
    else []
  -- (binders whose domains use variables of the result come after all of them, but not after
  -- a binder that an earlier claim opened and that this sentence does not name: `Then for
  -- every $y$ with $y^2<a$, we have $a>0$. Moreover, for every $z$ with $z>a$, we have $z>0$.`
  -- is not about `y`. The conditions of the binders after it are lowered past it)
  let inherited := if !domEnv.isEmpty then
      let es := st.envBinders
      let drop : List Nat := (es.zipIdx.filter fun (b, _) => st.openBinders.contains b && !usedEnv.contains b).map (·.2)
      let mentions (j r : Nat) : Bool := match es[j]? with
        | some b => b.pred.any fun p => Tm.subst (.num 0) (j - r) p != Tm.subst (.num 1) (j - r) p
        | none => false
      -- (only where no binder that stays is about it)
      if drop.isEmpty || drop.any (fun r => (List.range es.length).any fun j => r < j && !drop.contains j && mentions j r) then es
      else es.zipIdx.filterMap fun (b, j) =>
        if drop.contains j then none else
        some { b with pred := b.pred.map fun p =>
          (drop.filter (· < j)).foldl (fun p r => Tm.subst (.num 0) (j - r) p) p }
    else usedEnv
  -- (the binders' domains are in the scope of the inherited binders)
  let stB ← get
  let bs ← bindersInfos binds inherited
  -- (the binders that later sentences inherit are in the scope of every binder of the result)
  let bsEnv ← if domEnv.isEmpty || inherited.length == st.envBinders.length then pure bs else do
    let stC ← get
    set stB
    let r ← bindersInfos binds st.envBinders
    set stC
    pure r
  checkThreshold known bs
  -- (not the object of `every NP`, which only its sentence names: the variable that the grammar
  -- gives it, the last binder)
  let kept := (bsEnv.reverse.dropWhile fun b => b.name == w!"ve" || b.name == w!"\\everyobj").reverse
  if inResult && !kept.isEmpty then
    -- (a binder is in the scope of those before it in the list: new binders that use
    -- variables of the result come after them)
    if domEnv.isEmpty then
      modify fun st => { st with envBinders := kept ++ dropShadowed st.envBinders (kept.map (·.name)) }
    else modify fun st => { st with envBinders := st.envBinders ++ kept }
    modify fun st => { st with openBinders := kept ++ st.openBinders }
  let allBs := inherited ++ bs ++ onVar.toList
  let sc := scopeOf allBs
  let rec go : Nat → List CClause → Option MT → M (List Nat)
    | 0, _, _ => pure []
    | _ + 1, [], _ => pure []
    | g + 1, cl :: rest, last =>
      let sources := origins[cls.length - (rest.length + 1)]?.getD []
      match cl.clause with
      | .exactlyOne noun v cond sat => do
        let some ni := lookupWords (← get).nouns noun | fail E.noun ((noun.intersperse [32]).flatten)
        let gty : Option Ty := ((← get).globs[ni]?).map (·.ty)
        let ty ← match gty with
          | some (.fn a .prop) => pure a
          | _ => fail E.type
        let sx := (v, ty) :: sc
        let cx ← prop sx none cond
        let sx' ← prop sx none sat
        let sy := (v, ty) :: sx
        let cy ← prop sy none cond
        let sy' ← prop sy none sat
        let uniq := Tm.all ty (.imp (.app (.glob ni) (.loc 0)) (.imp cy (.imp sy' (.eq (.loc 0) (.loc 1)))))
        modify fun st => { st with subject := some (.loc 0, ty) }
        -- the remaining clauses are in the scope of the unique element
        let inner ← rest.mapM fun cl' => clauseTm c sx none none cl'.clause
        let body := Tm.ex ty (conjAll ([Tm.app (.glob ni) (.loc 0), cx, sx', uniq] ++ inner))
        let id ← emit c (wrap allBs body) (cl.cites ++ rest.flatMap (·.cites)) (some (allBs.map (·.name))) (sources := sources)
        pure [id]
      | .ranges k target => do
        -- the binder of the map's variable (of the clause, or of the sentence) restricts
        -- the map's domain
        let some (v, _) := (← get).lastMaps[k]? | fail E.referent
        let cbs := (← bindersInfos cl.binds)
        let some b := (cbs ++ allBs).find? (·.name == v) | fail E.referent v
        let outer := (if cbs.isEmpty then allBs else inherited).filter (·.name != v)
        let p ← rangesTm (scopeOf outer) k b target
        let id ← emit c (wrap outer p) cl.cites (some (outer.map (·.name))) (sources := sources)
        let ids ← go g rest last
        pure (id :: ids)
      | k => do
        -- the variables of the clause's own binders, and the domains they range over
        let cbVars := cl.binds.flatMap fun b => match b with
          | .every vs _ => vs
          | .many bs => bs.flatMap fun b => match b with | .every vs _ => vs | _ => []
          | _ => []
        let cbDoms := cl.binds.flatMap fun b => match b with
          | .every _ d => [d]
          | .many bs => bs.filterMap fun b => match b with | .every _ d => some d | _ => none
          | _ => []
        -- a clause with its own binder is not in the scope of the sentence's opening
        -- binders; inherited binders bind the variables the clause uses
        let own := match k with | .scoped _ vs _ _ | .every vs _ _ => vs | _ => []
        -- `equality holds …` binds the variables of the inequality it refers to
        let stNow ← get
        let own := own ++ (if usesIneq k then ((stNow.lastIneq.map (·.1.map (·.name))).getD []) else [])
        let free := clauseFree stNow ((scopeOf bs).map (·.1) ++ cbVars ++ own) cl
        -- a domain of the clause's binders may use a variable of the result (`for every $v\in[0,s]$`)
        let domFree := (cbDoms.flatMap (freeIds 64 [])).filter fun n => !(stNow.globs.zipIdx.any fun (g, i) => g.key == n && Elab.visibleIn stNow i)
        let inh := usedBinders inherited (free ++ domFree ++ builtKept) (hasElement stNow) (opened := stNow.openBinders)
        let hasOwn := !cl.binds.isEmpty
        -- (the sentence's binders may depend on any inherited binder)
        let outer := if hasOwn then inh else (if domEnv.isEmpty then inh else inherited) ++ bs ++ onVar.toList
        let cbs := (← bindersInfos cl.binds outer)
        -- definitions inside the clause (`the mean $G\coloneqq\sqrt{ab}$`) and after it
        -- (`…, where $d\coloneqq …$`), in the scope of its binders
        let k ← inlineClause c (outer ++ cbs) cl.defs k
        -- `\forall I\in A\ \exists C_I: φ` with `C_I` a generic constant: the convention
        -- places the constant (after `I`, before the variables it is uniform in)
        let stG ← get
        let isGen (key : Codes) : Bool := stG.genericConsts.any fun g =>
          key == g.base || key.take (g.base.length + 1) == g.base ++ [95]
        let k := match k with
          | .fact (.quant true vs dom (.quant false gs _ body)) | .holds (.quant true vs dom (.quant false gs _ body))
          | .scoped (.quant true vs dom (.quant false gs _ body)) [] none none =>
            if !gs.isEmpty && gs.all isGen then Clause.scoped body vs (some dom) none else k
          | .fact (.quant false gs _ body) | .holds (.quant false gs _ body)
          | .scoped (.quant false gs _ body) [] none none =>
            if !gs.isEmpty && gs.all isGen then Clause.fact body else k
          | _ => k
        -- generic constants (`C_m`): existential, after the binders of their indices
        let bases := stG.genericConsts.map (·.1)
        let gens := if bases.isEmpty then [] else
          ((clauseMaths k).flatMap (genericsOf bases 64)).filter (fun (key, _) =>
            !(stG.globs.any (·.key == key)) && !((outer ++ cbs).any (·.name == key)))
        let gens := gens.foldl (fun acc g => if acc.any (·.1 == g.1) then acc else acc ++ [g]) []
        -- the convention of a constant: the latest for its letter
        let convOf (key : Codes) : GenericConst :=
          ((stG.genericConsts.filter fun g => key == g.base || key.take (g.base.length + 1) == g.base ++ [95]).getLast?).getD {base := key}
        let gbs : List (BindInfo × GenSpec) := gens.map fun (key, idx) =>
          let g := convOf key
          let pred : Option Tm := if g.sign == 1 then some (.lam .real .tt (.lt (.num 0) (.loc 0)))
            else if g.sign == 2 then some (.lam .real .tt (.le (.num 0) (.loc 0))) else none
          (⟨key, .real, pred⟩, { allowed := idx ++ g.deps, fixedOk := g.fixedOk, uniform := g.uniform, strict := g.strict })
        -- a clause's own binder that a constant may depend on (its index: `… for every
        -- integer $m\ge0$`) binds before the constant: it becomes a binder of the claim
        let mayDepend (vs : List Codes) : Bool := gbs.any fun (_, s) => s.allowed.any vs.contains
        let (k, ownBs) ← match k with
          | .scoped f vs (some d) eq =>
            if mayDepend vs then do
              let bis ← declaredInts (← binderInfosRaw.everyIn (scopeOf (outer ++ cbs)) vs d (outer ++ cbs))
              pure (Clause.scoped f [] none eq, bis)
            else pure (k, [])
          | .forEveryNP c' np => do
            if gens.isEmpty then pure (k, []) else
            let b ← nounPhrase np (scopeOf (outer ++ cbs))
            if mayDepend [b.name] then pure (c', [b]) else pure (k, [])
          | _ => pure (k, [])
        let fixedNames := stG.fixed.map (·.2.name)
        let some order := placeGenerics gbs (outer ++ cbs ++ ownBs) fixedNames
          | fail E.unsupported
        let p ← clauseTm c (scopeOf (order.map (·.1))) onVar last k
        -- an inequality about the bound variables is the referent of a later
        -- `equality holds exactly when …`
        match k with
        | .fact f | .holds f | .scoped f [] none _ =>
          if !(outer ++ cbs).isEmpty && (inequality f).isSome then
            modify fun st => { st with lastIneq := some (outer ++ cbs, f) }
        | _ => pure ()
        let id ← emit c (if gens.isEmpty then wrap (outer ++ cbs) p else wrapMixed order p) cl.cites
          (if gens.isEmpty then some ((outer ++ cbs).map (·.name)) else none) (some ((outer ++ cbs).map (·.name))) (sources := sources)
        let ids ← go g rest (match rhsOf k with | some r => some r | none => last)
        pure (id :: ids)
  go 16 cls none

def claimSentence (c : SentCtx) (topic : Topic) (binds : List Bind) (cls : List CClause) : M (List Nat) := do
  -- definitions of the sentence (`… for $F(x)=e$`): made first; a later sentence may
  -- define the same symbol again (`Similarly, … for $F(x)=e'$`), and then means that one
  let fds := cls.flatMap (·.forDefs)
  for d in fds do
    let key := match d with
      | .chain (.app h _) _ | .chain h _ => (Elab.symKey h).getD []
      | _ => []
    let st ← get
    let old := st.forGlobs.filter fun i => (st.globs[i]?).any (·.key == key) && Elab.visibleIn st i
    -- (the earlier one is no longer visible: its environment is one that never is current)
    modify fun st => { st with locals := st.locals.map fun (i, e) => if old.contains i then (i, 1000000000) else (i, e) }
    let n0 := (← get).globs.length
    discard <| inlineDef c [] d
    let n1 := (← get).globs.length
    -- (in the running text, the definition is local to its section's text: as in a proof)
    modify fun st => { st with forGlobs := st.forGlobs ++ (List.range (n1 - n0)).map (n0 + ·) }
    if c.ctx.kind == .text then
      modify fun st => { st with locals := st.locals ++ (List.range (n1 - n0)).map fun k => (n0 + k, c.ctx.env) }
  -- (a type of the result that is built from its types — a product, a domain, a quotient —
  -- and that the reading reaches where no formula names it by a variable (`there is
  -- $p\in X\times Y$`): the claim is read again with that type among its variables, in the
  -- order of the result, so that the types it is built from are bound before it)
  let st0 ← get
  let ids ← claimSentenceCore c topic binds cls
  let st1 ← get
  let closed := st1.closedKinds.drop st0.closedKinds.length
  let kindsOf (bs : List BindInfo) : List Nat := bs.filterMap fun b => match b.ty with | .kind k => some k | _ => none
  let envKinds := kindsOf st0.envBinders
  let built := st0.envBinders.filter fun b => match b.ty, b.pred with
    | .kind k, some p => closed.contains k && (tvarsIn p).any fun j => j != k && envKinds.contains j
    | _, _ => false
  if built.isEmpty then pure ids else
  set st0
  claimSentenceCore c topic binds cls (built.map (·.name))

/-- The number of quantities that the article has introduced without defining them:
the definitions whose value is a constant after those of the vocabulary. -/
def undefinedCount (st : St) : Nat :=
  (st.values.filter fun v => match v with
    | .const j => st.vocab.consts.length ≤ j
    | _ => false).length

/-- `Let $\chi(G)$ denote the chromatic number of a graph $G$.`: the symbol `\chi` for a
quantity that neither the article nor its vocabulary defines. Its arguments are the
variables of the noun phrases, in the order of the left side, and its values are of the
kind that its name says: a `number` (`constant`, `value`, `quantity`) is a real number, and
a name that ends with a noun (`complement graph`) is an object of that noun's type. No
property of the values is assumed. The symbol is a definition of the article whose
value is a constant without a meaning (`#leanify_semantics` declares it `opaque`): what
is proved about it holds whatever it is. -/
def undefinedDef (c : SentCtx) (lhs : MT) (words : List Codes) (args : List (List Chunk)) :
    M (List Nat × List Nat) := do
  if c.ctx.kind != .text then fail E.prose
  let st ← get
  let V := st.vocab
  -- the kind of its values: the last word before an `of` of the name
  let head := words.takeWhile (· != w!"of")
  let resTy ← match head.getLast? with
    | none => fail E.unsupported
    | some w =>
      if [w!"number", w!"constant", w!"value", w!"quantity"].contains w then pure Ty.real else
      let cs : List Chunk := head.map Chunk.w
      -- the noun at its end, the longest first
      let noun := (List.range head.length).findSome? fun p =>
        V.nouns.findSome? fun n => match matchPhrase n.sing (cs.drop p) with
          | some (none, []) => some n.ty
          | _ => none
      match noun with
      | some t => pure t
      | none => fail E.finding (quoted head ++ w!" does not say what kind of object it is: the name of a quantity that the article does not define ends with a word for a number (the chromatic number of a graph $G$), with a noun of the article (the line graph of a graph $G$), or with a word that the preamble declares, as a noun (\\usepackage[notions={" ++ (head.getLast?.getD []) ++ w!"}]{leanify}) or as the name of a number (\\usepackage[quantities={" ++ (head.getLast?.getD []) ++ w!"}]{leanify})")
  -- the left side: a symbol, or a symbol applied to the variables of the arguments
  let (key, vars) ← match lhs with
    | .app h as => do
      let some k := Elab.symKey h | fail E.unsupported
      let vs ← as.mapM fun a => match Elab.symKey a with
        | some v => pure v
        | none => fail E.unsupported
      pure (k, vs)
    | m => do
      let some k := Elab.symKey m | fail E.unsupported
      pure (k, [])
  let bs ← args.mapM fun np => nounPhrase np
  if vars.eraseDups.length != vars.length || vars.length != bs.length ||
      !(vars.all fun v => bs.any (·.name == v)) then
    fail E.finding (w!"the arguments of " ++ key ++ w!" are the variables of the noun phrases after its name, each once (Let $\\chi(G)$ denote the chromatic number of a graph $G$.)")
  let ordered := vars.filterMap fun v => bs.find? (·.name == v)
  if (← lookupGlob key).isSome then fail E.redefined key
  let j := V.consts.length + undefinedCount st
  let i ← addGlob ⟨key, tyWrap (ordered.map (·.ty)) resTy, ordered.map (·.pred), false, 1⟩ (.const j)
  modify fun st => { st with named := st.named ++ [(words, i)] }
  pure ([i], [])

/-- The definition of `L` (`j(n)`) by a description: the least (greatest) number that the
noun phrase and the clause describe, defined only when there is one; or how many numbers
they describe, defined only when finitely many. The variables of `L` range as the
binders `bs` before it say (the real numbers otherwise); the variables of the result or
section the description uses are implicit parameters. -/
def descDef (c : SentCtx) (bs : List BindInfo) (lhs : MT) (kind : DescKind) (np : List Chunk)
    (cond : Option Clause) : M (List Nat × List Nat) := do
  let (hd, args) := match lhs with
    | .app h as => (h, as)
    | _ => (lhs, [])
  let some key := Elab.symKey hd | fail E.finding w!"the symbol a sentence defines is a name ($X$, $d_0$, $\\Gamma$) or a function of variables ($f(x,y)$)"
  let argNames ← args.mapM fun a => match a with | .id n => pure n | _ => fail E.finding w!"the symbol a sentence defines is a name ($X$, $d_0$, $\\Gamma$) or a function of variables ($f(x,y)$)"
  let st ← get
  -- the variables the description uses, apart from its own (not the values of its modifiers,
  -- `$n$` in `primes less than $n$`)
  let own := npVars (withoutSlotArgs st.vocab np)
  let maths := (mathsOf np).filterMap Math.parseFormula ++ (cond.map clauseMaths).getD []
  let ids := (maths.flatMap (freeIds 64 [])).filter (!own.contains ·)
  let used := ids ++ implicitVars st (ids ++ maths.flatMap (subKeys 64))
  let imp := bs.filter fun b => used.contains b.name && !argNames.contains b.name
  let argInfo : List BindInfo := argNames.map fun n => match bs.find? (·.name == n) with
    | some b => b
    | none => ⟨n, .real, none⟩
  let all := imp ++ argInfo
  let sc := scopeOf all
  let b ← nounPhrase np sc
  if b.ty != .real then fail E.type
  let inner ← match cond with
    | some cl => do
      if b.name.isEmpty then fail E.unsupported
      clauseTm c ((b.name, b.ty) :: sc) none none cl
    | none => pure .tt
  -- `P x`: the noun phrase and the clause about `x`, where `x` is bound
  let px := match cond with
    | some _ => Tm.and (holdsAt b.pred (.loc 0)) inner
    | none => holdsAt b.pred (.loc 0)
  let v := match kind with
    | .least => Tm.the .real (.and px (.all .real (.imp (shift 1 1 px) (.le (.loc 1) (.loc 0)))))
    | .greatest => Tm.the .real (.and px (.all .real (.imp (shift 1 1 px) (.le (.loc 0) (.loc 1)))))
    | .count => Elab.cardTm (.lam .real .tt px)
  let value := all.foldr (fun b acc => Tm.lam b.ty (holdsAt b.pred (.loc 0)) acc) v
  let ty := all.foldr (fun b acc => Ty.fn b.ty acc) Ty.real
  let i ← addGlob ⟨key, ty, all.map (·.pred), false, 1⟩ value
  if !(Elab.dropKinds imp).isEmpty then modify fun st => { st with implicits := st.implicits ++ [(i, (Elab.dropKinds imp).map (·.name))] }
  if localDef c then modify fun st => { st with locals := st.locals ++ [(i, c.ctx.env)] }
  pure ([i], [])

/-- The conditions that say which numbers are the indices of a family, formulas of the letter
`n` of the index: of `$n\in A$`, of `integer $n\ge1$`, `natural number $n$`, `positive integer
$n$`, with the conditions after them. `none`: the binder is of another letter, or of objects
that are no numbers. -/
def familyConds (b : Bind) (n : Codes) : Option (List MT) :=
  let mem (d : MT) : MT := .chain (.id n) [(.mem, d)]
  let rec go : Nat → Bind → Option (List MT)
    | 0, _ => none
    | f + 1, b =>
      match b with
      | .every [v] d => if v == n then some [mem d] else none
      | .ifCond φ => some [φ]
      | .hyp b => go f b
      | .many bs => (bs.mapM (go f)).map List.flatten
      | .noun cs => do
        let ws ← cs.dropLast.mapM fun c => match c with | .w w => some (Grammar.lower w) | _ => none
        let .m ts ← cs.getLast? | none
        let own : List MT ← match Math.parseFormula ts with
          | some (.id v) => if v == n then some [] else none
          | some (.chain (.id v) rels) => if v == n then some [MT.chain (.id v) rels] else none
          | _ => none
        let int := mem (.id w!"\\mathbb{Z}")
        let base : List MT ←
          if ws == [w!"integer"] || ws == [w!"integers"] then some [int]
          else if ws == [w!"natural", w!"number"] || ws == [w!"natural", w!"numbers"] then some [mem (.id w!"\\mathbb{N}")]
          else if ws == [w!"positive", w!"integer"] || ws == [w!"positive", w!"integers"] then
            some [int, .chain (.id n) [(.gt, .num 0)]]
          else if ws == [w!"nonnegative", w!"integer"] || ws == [w!"nonnegative", w!"integers"] then
            some [int, .chain (.id n) [(.ge, .num 0)]]
          else none
        some (base ++ own)
      | _ => none
  go 8 b

/-- `Let B, …, and let DEFS.`: variables of the rest of the result or proof (of the section,
in the running text), and definitions local to it. -/
def assumeIn (c : SentCtx) (binds : List Bind) (defs : List MT) : M (List Nat × List Nat) := do
  -- (a domain may use the variables of the result: `Let $n\ge1$. Let $x_1,\ldots,x_n$ be
  -- real numbers.`; these binders come after all of them)
  let st0 ← get
  -- (a noun of the article with the complement of its definition, `Let $R$ be a lift.`; the
  -- variables that its notion was defined with are variables of the binder too)
  let binds := binds.map fun b => match b with
    | .noun np => Bind.noun (objNounComplement st0.objNouns np)
    | b => b
  let envNames := match c.ctx.kind with | .text => [] | _ => st0.envBinders.map (·.name)
  let bNames := bindNames st0 envNames binds
  let domEnv := (((bindMaths binds).flatMap fun m => seqFree st0 bNames m (freeIds 64 bNames m)) ++ notionVars st0).filter envNames.contains
  -- (the domain of a set, `Notation.domainBinder`, comes after them too: the set may be one
  -- that a formula of the result names, with the variables of the result in it)
  let late := !domEnv.isEmpty || bNames.any fun n => [92, 64, 83].isPrefixOf n
  let bs := (← bindersInfos binds (if late then st0.envBinders else []))
  match c.ctx.kind with
  | .text =>
    modify fun st => { st with fixed := bs.map (c.ctx.sec, ·) ++ st.fixed.filter fun (_, x) => !(bs.any (·.name == x.name)) }
  | _ =>
    if !late then
      modify fun st => { st with envBinders := bs ++ dropShadowed st.envBinders (bs.map (·.name)) }
    else modify fun st => { st with envBinders := st.envBinders ++ bs }
  let st ← get
  let scope := match c.ctx.kind with
    | .text => (st.fixedAt c.ctx.sec)
    | _ => st.envBinders
  let ds ← defs.mapM (inlineDef c scope)
  pure (ds, [])

/-! ## Hypotheses of a result or a proof -/

/-- A hypothesis is a statement about the variables of the result or proof: it is read
once where it is made, so that a hypothesis without a reading fails there and not in
every sentence after it. -/
def checkHyp (c : SentCtx) (h : Clause) : M Unit := do
  let st ← get
  let fixedNames := (st.fixedAt c.ctx.sec).map (·.name)
  let r ← tryCatch (do discard <| clauseTm c (scopeOf st.envBinders) none none h; pure none)
    fun e => pure (some e)
  set st
  match r with
  | some e => if e.code == E.undefined && fixedNames.contains e.detail then pure () else throw e
  | none => pure ()

/-- `Assume that …`, `Suppose …`: hypotheses of the following sentences of the result or
proof, or of the list item the sentence is in. They last until the proof or the item
ends, until a contradiction refutes them, or until another case takes their place:

* an assumption after another is added to it (`Assume that $y>0$.` after `Assume that
  $x>0$.`), and ends on its own;
* `Assume further that …` belongs to the assumption before it: the two end together;
* `Assume now that …` (`next`, `instead`, `conversely`) begins another case: it takes the
  place of the latest assumption of the proof (of the item).

A formula with a new variable (`Assume $c>0$.`, `Suppose $x\in A$.`) binds it, as `Let`
does. In a result, a claim that uses none of the variables of a hypothesis (nor of the
hypotheses that it is made under) is made without it, as without the conditions of the binders
that it does not use. -/
def supposeIn (c : SentCtx) (hyps : List Clause) (additive caseLike contra : Bool) (asBinder : Option Bind) :
    M (List Nat × List Nat) := do
  if c.ctx.kind == .text then fail E.prose
  let st ← get
  let known := st.envBinders.map (·.name) ++ (st.fixedAt c.ctx.sec).map (·.name)
  -- (`lpha_X` of a natural transformation `lpha` that the result binds, `subBaseVars`: a
  -- term of it, no new variable)
  let newVars (b : Bind) : Bool :=
    let subs := ((bindMaths [b]).flatMap (subBaseVars st [])).filter known.contains
    (bindNames st known [b]).any fun n =>
      !known.contains n && !(subs.any fun k => n.take (k.length + 1) == k ++ [95])
  -- (a symbol that the article or the result has defined is no new variable: `Suppose that
  -- $K\subseteq A$.` about the set `K` defined before is a hypothesis)
  let defined ← match asBinder with
    | some (.every vs _) => vs.allM fun v => do pure (← Elab.lookupGlob v).isSome
    | _ => pure false
  match asBinder with
  -- (a map bound with its adjectives, then the other hypotheses: `Suppose $f\colon A\to B$ is
  -- differentiable and $f'$ is bounded.`)
  | some (.many [b]) =>
    if contra then fail E.unsupported
    discard <| assumeIn c [b] []
    if hyps.isEmpty then return ([], [])
  | some b =>
    if !contra && !defined && newVars b then return ← assumeIn c [b] []
    -- (`Suppose that $f$ is a NP with …` read only as `Let`: of a variable bound already, or
    -- for contradiction, it is not read)
    else if hyps.isEmpty then fail E.unsupported
  | none => pure ()
  let item := c.ctx.items.headD 0
  -- the assumptions of this proof (of this item), not the headings of its cases
  let own (h : Hyp) : Bool := h.item == item && h.env == c.ctx.env && !h.heading
  let latest : Option Hyp := (st.envHyps.filter own).getLast?
  -- another case: the latest assumption ends
  if caseLike then
    match latest with
    | some l => modify fun st => { st with envHyps := st.envHyps.filter fun h => !(own h && h.group == l.group) }
    | none => pure ()
  let group : Nat := if additive then (latest.map (·.group)).getD c.idx else c.idx
  for h in hyps do
    -- a condition with a new variable binds it (`Assume $c>0$.`, as `Let $c>0$.`)
    let cond : Option Bind := match h with
      | .fact φ => if newVars (.ifCond φ) then some (.ifCond φ) else none
      | _ => none
    match cond with
    | some b =>
      if contra then fail E.finding w!"a hypothesis for contradiction about a variable it introduces: say that there is one (Suppose, for contradiction, that there is $c>0$ such that …)"
      discard <| assumeIn c [b] []
    | none =>
      let h ← expandStmt c h
      -- (in a result, a letter that nothing defines in a hypothesis, `Let
      -- $f\colon\mathbb{R}\to\mathbb{R}$ be differentiable at $x_0$.`: a number, a variable of the
      -- result, bound before the hypothesis)
      let isResult := match c.ctx.kind with | .result _ => true | _ => false
      let st1 ← get
      match ← tryCatch (do checkHyp c h; pure none) (fun e => pure (some e)) with
      | none => pure ()
      | some e =>
        let letter (ch : Nat) : Bool := (97 ≤ ch && ch ≤ 122) || (65 ≤ ch && ch ≤ 90)
        let name := (subNameFor (clauseMaths h) e.detail).getD e.detail
        let ok := match name with
          | [ch] => letter ch
          | ch :: 95 :: ds => letter ch && !ds.isEmpty && ds.all fun d => 48 ≤ d && d ≤ 57
          | _ => false
        if !isResult || contra || e.code != E.undefined || !ok then throw e
        set st1
        discard <| assumeIn c [.every [name] (.id w!"\\mathbb{R}")] []
        checkHyp c h
      modify fun st => { st with
        envHyps := st.envHyps ++ [({ item, contra, heading := false, env := c.ctx.env, sent := c.idx, clause := h, group } : Hyp)],
        hypUsed := false }
  pure ([], [])

/-- The heading of a case, `\item \emph{$x\ge0$.}`: a hypothesis of the sentences of its
item. Outside a result or a proof, or outside a list, it is prose. -/
def caseIn (c : SentCtx) (hyps : List Clause) : M (List Nat × List Nat) := do
  if c.ctx.kind == .text then fail E.prose
  let item :: _ := c.ctx.items | fail E.prose
  for h in hyps do
    checkHyp c h
    modify fun st => { st with
      envHyps := st.envHyps ++ [({ item, contra := false, heading := true, env := c.ctx.env, sent := c.idx, clause := h, group := c.idx } : Hyp)],
      hypUsed := false }
  pure ([], [])

/-- `This is a contradiction.`, `…, a contradiction.`: the claims of the sentence, and
then the false statement, under the hypotheses made. It refutes the latest hypothesis
made for contradiction, which ends here with the hypotheses made after it; without one,
the latest assumption of the proof (with what `Assume further` added to it). The claims
made under what it refutes are marked: their hypotheses are not meant to hold together. -/
def contradictionIn (c : SentCtx) (topic : Topic) (binds : List Bind) (cls : List CClause) (cites : List Codes) :
    M (List Nat × List Nat) := do
  if c.ctx.kind == .text then fail E.prose
  let st ← get
  if st.envHyps.isEmpty then
    fail E.finding w!"a contradiction without a hypothesis: say what is assumed (Suppose, for contradiction, that …)"
  -- the assumptions of this result or proof (not its cases, not the hypotheses of the result)
  let own := st.envHyps.zipIdx.filter fun (h, _) => h.env == c.ctx.env && !h.heading
  let from? : Option Nat := match (own.filter (·.1.contra)).getLast? with
    | some (_, k) => some k
    | none =>
      match own.getLast? with
      | some (l, _) => (own.find? fun (h, _) => h.group == l.group).map (·.2)
      | none => none
  -- where what it refutes begins: that hypothesis, or else the heading of the case, or
  -- else the proof
  let start : Nat := match from? with
    | some k => ((st.envHyps[k]?).map (·.sent)).getD c.idx
    | none => (((st.envHyps.filter fun h => h.env == c.ctx.env).getLast?).map (·.sent)).getD 0
  let n0 := (← get).globs.length
  let ids ← if cls.isEmpty then pure [] else claimSentence c topic binds cls
  let ids' ← claimSentence c .none [] [⟨cites, .absurd, [], [], []⟩]
  let inEnv (cl : Claim) : Bool := match cl.role with
    | .step e | .statement e => e == c.ctx.env
    | _ => false
  modify fun st => { st with
    envHyps := match from? with | some k => st.envHyps.take k | none => st.envHyps,
    claims := st.claims.map fun cl => if inEnv cl && start ≤ cl.sent then { cl with refuted := true } else cl,
    hypUsed := false }
  let n1 := (← get).globs.length
  pure ((List.range (n1 - n0)).map (n0 + ·), ids ++ ids')

/-- A convention of the article: a noun the article names (`By a distribution we mean
a probability distribution on $\mathbb{N}_0$.`), which is a class like the article's
own, or words that stand for other words in the following sentences (`Throughout,
increasing means non-decreasing.`). -/
def meaningDef (ws : List Codes) (rhs : List Chunk) (noun : Bool) : M (List Nat × List Nat) := do
  if noun then
    let b ← nounPhrase rhs
    if !b.name.isEmpty then fail E.unsupported b.name
    let p := b.pred.getD (.lam b.ty .tt .tt)
    let i ← addGlob ⟨[], .fn b.ty .prop, [none], false, 1⟩ p
    let plural := ws.dropLast ++ (ws.getLast?.map (· ++ [115])).toList
    modify fun st => { st with nouns := st.nouns ++ [(ws, i), (plural, i)], classes := st.classes ++ [(ws, i)] }
    pure ([i], [])
  else
    let toks ← rhs.mapM fun c => match c with
      | .w w => pure (Tok.word w)
      | .p c => pure (Tok.punct c)
      | _ => fail E.unsupported
    modify fun st => { st with wordAliases := st.wordAliases ++ [(ws, toks)] }
    pure ([], [])

/-- Compile one sentence: definitions and claims, or a reason it has none. -/
def sentence (c : SentCtx) (s : Sent) : M (List Nat × List Nat) := do
  match s with
  | .defClass sym plural np => defClass sym plural np
  | .defIs b items => do
    let bs ← binderInfos b
    let [bi] := bs | fail E.unsupported
    -- `the X and the Y are DISPLAY` with one definition each
    let items := items.flatMap fun it => match it.defn with
      | .conj xs =>
        let parts := (it.name.splitOn w!"and").map fun ws => ws.filter (· != w!"the")
        if parts.length == xs.length then (xs.zip parts).map fun (x, n) => ({ it with defn := x, name := n } : DefItem)
        else xs.map fun x => ({ it with defn := x } : DefItem)
      | _ => [it]
    let rs ← items.mapM (defItem c bi)
    pure (rs.flatMap (·.1), rs.flatMap (·.2))
  | .constDefs b defs labels => do
    match b with
    | some bd => do
      -- inside a result or a proof (`For $v\in[0,s]$ and $w\in[0,1-s]$, set $g_v(w)\coloneqq…$`
      -- with `s` bound by the result), the variables it uses are implicit parameters
      let env := (← get).envBinders
      let maths := defs ++ (match bd with
        | .every _ d => [d]
        | .many bs => bs.filterMap fun b => match b with | .every _ d => some d | _ => none
        | _ => [])
      -- a variable of the result (it shadows a definition of the same name)
      let used := (maths.flatMap fun m => freeIds 64 [] m ++ subKeys 64 m).eraseDups.filter fun n => env.any (·.name == n)
      let used := used ++ lawIds (← get) maths (maths.flatMap fun m => freeIds 64 [] m)
      let imp := if c.ctx.kind == .text then [] else usedBinders env used (fun _ => true) (standing := true)
      let bis ← match bd with
        | .many bs => bindersInfos (bs.map id) imp
        | .every vs d => bindersInfos [.every vs d] imp
        | bd => binderInfos bd
      let binderNames := bis.map (·.name)
      let imp := imp.filter fun b => !binderNames.contains b.name
      -- `For $b\in(0,\frac12)$ and $x\in(1-b,1]$, set $z_-(x)\coloneqq…$`: the first variables
      -- of the binder that no defined symbol shows are implicit parameters of the
      -- definitions, supplied from the scope where the symbols are used
      let shown := (defs.flatMap fun m => match m with
        | .chain l _ => freeIds 64 [] l ++ subKeys 64 l
        | _ => []).eraseDups
      let hidden := bis.takeWhile fun b => !shown.contains b.name
      let (bis, imp) :=
        if !hidden.isEmpty && hidden.length < bis.length &&
            (bis.drop hidden.length).all (fun b => shown.contains b.name)
        then (bis.drop hidden.length, imp ++ hidden) else (bis, imp)
      let res ← match bis with
        | [bi] => if imp.isEmpty then constDefs c (some bi) defs labels else multiDefs bis defs labels imp
        | _ :: _ :: _ => multiDefs bis defs labels imp
        | [] => fail E.finding w!"`On $D$, put …`: a definition under `On $D$` is a function of a variable of $D$; name it (For $x\\in D$, set $f(x)\\coloneqq …$)"
      -- a function or a family defined inside a result or a proof is local to it, like a
      -- constant defined there (`localDef`: not in a definition environment)
      if localDef c then
        modify fun st => { st with locals := st.locals ++
          (res.1.filter fun i => (st.locals.lookup i).isNone).map fun i => (i, c.ctx.env) }
      -- in the statement of a result, the parameter of a family it defines stays bound in
      -- its later sentences and its proof (`For $t\in[0,1]$, let $Q_t(u,v)\coloneqq …$.
      -- Then $Q_t$ is a copula.`)
      if c.ctx.kind matches .result _ then
        let idx := defs.filterMap fun m => match m with
          | .chain (.app h _) _ | .chain h _ => match h with
            | .sub (.id _) (.id p) => some p
            | _ => (familyKey h).map (·.2)
          | _ => none
        let keep := bis.filter fun b => idx.contains b.name
        unless keep.isEmpty do
          modify fun st => { st with envBinders := keep ++ st.envBinders.filter fun x => !(keep.any (·.name == x.name)) }
      pure res
    | none =>
      -- `We set $B_{1/2}\coloneqq A_{1/2}$.` for a family `B` of the article: the family at
      -- one further parameter (`addGlob` joins it to the family on its domain)
      let atPoint : Option (Codes × MT × MT) := match defs with
        | [.chain (.sub (.id k) e) [(.defeq, rhs)]] => if (freeIds 64 [] e).isEmpty then some (k, e, rhs) else none
        | _ => none
      match atPoint with
      | some (k, e, rhs) =>
        match ← Elab.lookupFam k with
        | some (_, old) =>
          match old.ty with
          | .fn t cod => do
            let (et, ety) ← term F [] none e
            let et ← Elab.coerce et ety t
            let (rt, rty) ← term F [] none rhs
            let rt ← Elab.coerce rt rty cod
            let p := Tm.lam t .tt (.eq (.loc 0) (shift 1 0 et))
            let i ← addGlob ⟨k, old.ty, some p :: old.doms.drop 1, true, 1⟩ (Tm.lam t (.app (shift 1 0 p) (.loc 0)) (shift 1 0 rt))
            pure ([i], [])
          | _ => constDefs c none defs labels
        | none => constDefs c none defs labels
      | none => constDefs c none defs labels
  | .defByFamily b sg pieces labels => do
    let [bi] ← binderInfos b | fail E.unsupported
    defByFamily c bi sg pieces labels
  | .defReads b _ sg disp labels => do
    let [bi] ← binderInfos b | fail E.unsupported
    defReads c bi sg disp labels
  | .defBy sg pieces labels obs => defBy c sg pieces labels obs
  | .denotedBy name sym => denotedBy name sym
  | .letDenote b sym np => do
    let [bi] ← binderInfos b | fail E.unsupported
    letDenote bi sym np
  | .defsNamed defs labels np => defsNamed c defs labels np
  -- the random pair of a result: its joint law is a variable of the result, a probability
  -- measure on `ℝ × [0,1]` whose second coordinate is uniform (see `St.randomPair`)
  | .randomVar y integ df cont => do
    if c.ctx.kind == .text then fail E.prose
    modify fun st => { st with randomPair := some (st.curEnv, y, none, df, integ, cont) }
    -- (`Let $X$ be a random variable.`, with a noun `random variable` in the vocabulary: one of
    -- them, until a second makes the two a random pair, `uniformVar`)
    let rv : List PItem := [.w w!"random", .w w!"variable"]
    if !integ && df.isNone && !cont && (← get).vocab.nouns.any (fun n => n.sing == rv && n.arg.isNone) then
      return ← assumeIn c [.noun [.w w!"random", .w w!"variable", .m [.id y]]] []
    pure ([], [])
  | .uniformVar z dom => do
    if c.ctx.kind == .text then fail E.prose
    let st ← get
    let some (e, y, none, df, integ, cont) := st.randomPair | fail E.prose
    if e != st.curEnv then fail E.prose
    -- (the first variable, bound as a random variable of the vocabulary: now of the pair)
    if let some b := st.envBinders.head? then
      if b.name == y && b.ty != .real then
        modify fun st => { st with envBinders := st.envBinders.drop 1 }
    let some iv ← Elab.intervalType dom | fail E.unsupported
    let (some pl, some pu, some pi, some pd) := (iv.pairLaw, iv.pairUniform, iv.pairInt, iv.pairDf) | fail E.unsupported
    let lawTy : Ty := .fn (.fn .real (.fn iv.ty .prop)) .real
    let law := Tm.loc 0
    let conds := [Tm.app (.const pl) law, Tm.app (.const pu) law] ++
      (if integ then [Tm.app (.app (.const pi) law) (Tm.lam .real .tt (Tm.lam iv.ty .tt (.loc 1)))] else []) ++
      (if cont && df.isSome then
        [Tm.app (.app (.prim .continuousOn) (Tm.app (.const pd) law)) (Tm.lam .real .tt .tt)] else [])
    let bi : BindInfo := ⟨w!"\\mathbb{P}", lawTy, some (Tm.lam lawTy .tt (conjAll conds))⟩
    modify fun st => { st with envBinders := st.envBinders ++ [bi], randomPair := some (e, y, some z, df, integ, cont) }
    pure ([], [])
  | .weSay sb ph o cond vs d => weSay sb ph o cond vs d
  | .letFamily ib a n obj => do
    -- (a family of the result or proof: `a` is a function of the index, whose value at each
    -- index is such an object; the type of the objects is that of one of them, read with the
    -- index bound)
    if c.ctx.kind == .text then
      fail E.finding w!"a family of objects, one for each index, is bound in the result or the proof that uses it (For every integer $n$ let $a_n$ be …)"
    let some conds := familyConds ib n
      | fail E.finding w!"the indices of a family are the numbers, or the elements of a set, that a formula or a noun of numbers says of one letter: For every integer $n\\ge1$ let $a_n$ be …, For $v\\in V$ let $N_v$ be …"
    let st0 ← get
    let before := st0.envBinders
    if before.any (·.name == a) then fail E.shadow a
    -- (the type of the indices: the real numbers, or the type of the elements that the binder
    -- is of, `For every $v\in V$ let $a_v$ be …`)
    let it : Ty ← match ← tryCatch (some <$> binderInfos ib before) (fun _ => pure none) with
      | some bis => match bis.getLast? with
        | some bi => if bi.name == n then pure bi.ty else fail E.unsupported
        | none => fail E.unsupported
      | none => pure Ty.real
    if let .kind _ := it then fail E.unsupported
    set st0
    let scN : Scope := (n, it) :: scopeOf before
    let ps ← conds.mapM fun φ => do
      let (p, t) ← Elab.term 100000 scN none φ
      if t != .prop then fail E.type
      pure p
    let pn := Elab.conjAll (ps.filter (· != .tt))
    let nInfo : BindInfo := ⟨n, it, some (.lam it .tt (shift 1 1 pn))⟩
    let [o] ← bindersInfos [obj] (before ++ [nInfo])
      | fail E.finding w!"each member of a family is one object of a type that the result has bound before: name a product of sets first (Let $P=X\\times Y$.)"
    if o.name != a then fail E.unsupported
    if let .kind _ := o.ty then
      fail E.finding w!"a family of sets with a structure of their own (groups, spaces) is not read: a family is of elements, subsets or maps of the sets that the result has bound"
    let member : Tm := .app (.loc 1) (.loc 0)
    let q : Option Tm := match o.pred with
      | some (.lam _ .tt .tt) | none => none
      | some q => some (.app (Tm.subst member 0 (shift 2 2 q)) member)
    let fam : BindInfo := ⟨a, .fn it o.ty, q.map fun q =>
      .lam (.fn it o.ty) .tt (.all it (if pn == .tt then q else .imp (shift 2 1 pn) q))⟩
    let env := (← get).curEnv
    let others := (← get).families.filter fun (_, k, _, _) => k != a
    modify fun st => { st with envBinders := before ++ [fam], families := (env, a, n, conds) :: others }
    pure ([], [])
  | .defSteps b sets sym np whereDef => do
    let [bi] ← binderInfos b | fail E.unsupported
    let mut ds := []
    let mut cs := []
    for m in sets do
      let (d', c') ← setDef c bi m
      ds := ds ++ d'
      cs := cs ++ c'
    if let some (sg, disp, ls) := whereDef then
      let (d', c') ← defReads c bi sg disp ls
      ds := ds ++ d'
      cs := cs ++ c'
    let (d', c') ← letDenote bi sym np
    pure (ds ++ d', cs ++ c')
  | .claims topic binds cls => do
    -- definitions made inside the sentence (`where`, `the mean $G\coloneqq …$`)
    let n0 := (← get).globs.length
    let ids ← claimSentence c topic binds cls
    let n1 := (← get).globs.length
    pure ((List.range (n1 - n0)).map (n0 + ·), ids)
  | .fixScope wide binds => do
    -- (a convention that binds letters, in the running text: its letters are fixed to the end
    -- of the section, or of the article)
    if c.ctx.kind != .text then assumeIn c binds [] else
    let bs ← bindersInfos binds []
    if bs.isEmpty then fail E.unsupported
    let sec := if wide then Elab.everySection else c.ctx.sec
    modify fun st => { st with fixed := bs.reverse.map (sec, ·) ++ st.fixed.filter fun (_, x) => !(bs.any (·.name == x.name)) }
    pure ([], [])
  | .fix b defs labels => do
    -- in a result or a proof, `Fix $c>0$.` is `Let $c>0$.`
    if c.ctx.kind != .text then assumeIn c [b] defs else
    let [bi] ← binderInfos b | fail E.unsupported
    modify fun st => { st with fixed := (c.ctx.sec, bi) :: st.fixed.filter (·.2.name != bi.name) }
    if defs.isEmpty then pure ([], []) else constDefs c (some bi) defs labels
  | .defNotion subj name abbr cond noun =>
    -- (a clause about the subject: read as the clause of a claim about it)
    let cb : Option (Scope → M Tm) := match cond with
      | .clause cl => some fun sc => clauseTm c sc none none cl
      | _ => none
    defNotion subj name abbr cond cb noun
  | .defRelNotion subj name prep obj cond noun =>
    let cb : Option (Scope → M Tm) := match cond with
      | .clause cl => some fun sc => clauseTm c sc none none cl
      | _ => none
    defRelNotion subj name prep obj cond cb noun
  | .defVerb subj ws base obj cond =>
    let cb : Option (Scope → M Tm) := match cond with
      | .clause cl => some fun sc => clauseTm c sc none none cl
      | _ => none
    match obj with
    | some o => defRelNotion subj ws [] o cond cb false (some base)
    | none => defVerb1 subj ws base cond cb
  | .defMember subj cls cond binds => defMember subj cls cond binds
  | .notionSubject subj => do
    -- only the running text introduces the subject of later notions
    if c.ctx.kind != .text then fail E.prose
    let s ← tryCatch (nounPhrase subj) fun _ => fail E.prose
    if s.name.isEmpty then fail E.prose
    modify fun st => { st with notionSubject := some s }
    pure ([], [])
  | .defDesc b lhs kind np cond _ => do
    -- the variables of the section or result, then those of the binder before it
    let st ← get
    let ctx : List BindInfo := match c.ctx.kind with
      | .text => (st.fixedAt c.ctx.sec)
      | _ => st.envBinders
    let own ← match b with
      | some bd => binderInfos bd
      | none => pure []
    let bs := ctx.filter (fun x => !own.any (·.name == x.name)) ++ own
    descDef c bs lhs kind np cond
  | .assumeAll binds defs => assumeIn c binds defs
  | .asIn vars label => do
    -- `Let $x$, $y$ and $z$ be as in Theorem~\ref{t}.`: the variables of `t`, all of them, with
    -- its hypotheses, as the first variables of this result or proof
    if c.ctx.kind == .text then fail E.prose
    let st ← get
    let some e := st.resultEnvs.lookup label | fail E.unsupported label
    let bs := (st.resultBinders.lookup e).getD []
    let names := bs.map (·.name)
    if bs.isEmpty || vars.length != bs.length || !names.all vars.contains || !vars.all names.contains then
      fail E.finding (w!"`be as in` the result " ++ label ++ w!" names all of its variables: " ++
        ((names.map fun n => w!"$" ++ n ++ w!"$").intersperse w!", ").flatten)
    if !st.envBinders.isEmpty then fail E.unsupported
    let hyps := ((st.resultHyps.lookup e).getD []).filter fun h => h.item == 0 && !h.contra
    modify fun st => { st with envBinders := bs, envHyps := st.envHyps ++ hyps }
    pure ([], [])
  | .letSuchThatNP np hyp => do
    -- the object, then the property it is chosen with
    let (d1, c1) ← assumeIn c [.noun np] []
    let (d2, c2) ← supposeIn c [hyp] false false false none
    pure (d1 ++ d2, c1 ++ c2)
  | .letSuchThat v hyp defs => do
    -- the variable, then the property it is chosen with, then the definitions
    let (d1, c1) ← assumeIn c [.every [v] (.id w!"\\mathbb{R}")] []
    let (d2, c2) ← supposeIn c [hyp] false false false none
    let (d3, c3) ← if defs.isEmpty then pure ([], []) else assumeIn c [] defs
    pure (d1 ++ d2 ++ d3, c1 ++ c2 ++ c3)
  | .assume b => assumeIn c [b] []
  | .suppose hyps additive caseLike contra asBinder => supposeIn c hyps additive caseLike contra asBinder
  | .caseOf hyps => caseIn c hyps
  | .contradiction cites => contradictionIn c .none [] [] cites
  | .claimsContra topic binds cls => contradictionIn c topic binds cls []
  -- (it organizes a proof; elsewhere it is prose)
  | .organizes => if c.ctx.kind == .proof then pure ([], []) else fail E.prose
  | .usesFrom l φ => do
    if c.ctx.kind != .proof then fail E.prose
    let some e := (← get).proofEnvs.lookup l | fail E.prose
    modify fun st => { st with imports := (st.curEnv, e) :: st.imports }
    match φ with
    | some m =>
      let ids ← claimSentence c .none [] [{ cites := [], clause := .fact m }]
      pure ([], ids)
    | none => pure ([], [])
  | .undefined lhs words args => undefinedDef c lhs words args
  | .letters vs => do
    modify fun st => { st with letters := st.letters ++ vs.filter (!st.letters.contains ·) }
    pure ([], [])
  | .inductionOn v => do
    if c.ctx.kind != .proof then fail E.prose
    unless (((← get).resultBinders.lookup c.target).getD []).any (·.name == v) do
      fail E.finding w!"an induction on a variable that the result does not introduce: introduce it in the result (Let $n$ be a positive integer. Then …), so that the statement is a statement about it"
    modify fun st => { st with inductionVar := some (c.ctx.env, v) }
    pure ([], [])
  | .notation .. => fail E.unsupported
  | .meaning ws rhs noun => meaningDef ws rhs noun
  | .generic ms deps uni => do
    let bases ← ms.mapM fun (m, sign) => match m with
      | .id k => pure (k, sign)
      | .sub (.id k) _ => pure (k, sign)
      | _ => fail E.unsupported
    -- the variables of the formulas of a list (`$j,I$`)
    let varsOf (tss : List (List MTok)) : M (List Codes) := do
      let parts := tss.flatMap fun ts => (Grammar.topCommas (ts.length + 1) 0 [] ts []).filter (!·.isEmpty)
      parts.mapM fun p => do
        let some m := Math.parseFormula p | fail E.unsupported
        let some k := Elab.symKey m | fail E.unsupported
        pure k
    -- the dependencies: variables, and the fixed data (a phrase with `fixed`); a phrase
    -- that names neither is not read
    let (strict, depVars, fixedOk) ← match deps with
      | some (ms', ws) => do
        if ws.any (fun w => !w.contains w!"fixed") then fail E.dependence ((ws.find? (fun w => !w.contains w!"fixed")).getD [] |>.intersperse [32] |>.flatten)
        pure (true, ← varsOf ms', !ws.isEmpty)
      | none => pure (false, [], true)
    -- uniform in: variables; phrases only beside the list of dependencies (which already
    -- excludes them)
    if !strict && !uni.2.isEmpty then fail E.dependence ((uni.2.headD []).intersperse [32] |>.flatten)
    let uniVars ← varsOf uni.1
    if uniVars.any depVars.contains then fail E.unsupported
    let gcs : List GenericConst := bases.map fun (b, sign) =>
      { base := b, sign, deps := depVars, strict, fixedOk, uniform := uniVars }
    modify fun st => { st with genericConsts := st.genericConsts.filter (fun g => !bases.any (·.1 == g.base)) ++ gcs }
    pure ([], [])
  | .defDeriv b sets names dom cod anchors derivs labels => do
    let bi ← match b with
      | some bd => do
        let [bi] ← binderInfos bd | fail E.unsupported
        pure (some bi)
      | none =>
        -- the variable of the names' subscripts, fixed earlier in the section
        match names.head? with
        | some (.sub (.id _) (.id p)) => do
          match ((← get).fixedAt c.ctx.sec).find? (fun x => x.name == p) with
          | some x => pure (some x)
          | none => fail E.free p
        | _ => pure none
    let (d1, c1) ← match bi, sets with
      | _, [] => pure ([], [])
      | some x, _ => constDefs c (some x) sets []
      | none, _ => fail E.unsupported
    let (d2, c2) ← defDeriv bi names dom cod anchors derivs labels
    pure (d1 ++ d2, c1 ++ c2)

/-- `We write $T$ for $F$`, `We write $T$ if $F$`: the template `T` stands for the
formula `F` (in braces). `We write $T$ for the NAME`: a notion of the vocabulary,
whose variables are those of `T`, or `the set of NOUNS`, a class; it becomes a
definition of the article, and `T` stands for it. -/
def notationDef (toks : List PTok) (kind : Nat) (rhs : List Chunk) : M (List Nat × List Nat) := do
  let fs := Notation.formulas (toks.length + 1) toks []
  let some pat := fs.head? | fail E.unsupported
  let st ← get
  let push (tpl : Template) : M Unit := do
    if !tpl.pat.any (fun it => match it with | .fixed _ => true | _ => false) then fail E.unsupported
    modify fun st => { st with templates := st.templates ++ [tpl] }
  if kind == 2 then
    -- (`if $C^\top(u,v)\coloneqq C(v,u)$ denotes the transpose of $C$`: a formula that defines
    -- the symbol itself is the article's definition, whatever notion of the vocabulary has
    -- these words)
    if toks.any (·.tok == .cmd w!"coloneqq") then fail E.unsupported
    let key : Codes := w!"@n" ++ (toString st.templates.length).toList.map Char.toNat
    let V := st.vocab
    -- `We write $\operatorname{ord}(\sigma)$ for the order of a permutation $\sigma$`: a
    -- noun before a letter gives its type, which decides between notions with these words
    -- (of a permutation, of a group); the letter stays the argument
    let rec typed : Nat → List Chunk → List Chunk × List (List MTok × Ty)
      | 0, cs => (cs, [])
      | _ + 1, [] => ([], [])
      | f + 1, c :: cs =>
        let art := match c with | .w a => a == w!"a" || a == w!"an" | _ => false
        let hit := if !art then none else V.nouns.findSome? fun n =>
          match matchPhrase n.sing cs with
          | some (none, .m ts :: rest) => if (Notation.varTok ts).isSome then some (ts, n.ty, rest) else none
          | _ => none
        match hit with
        | some (ts, ty, rest) => let (r, acc) := typed f rest; (.m ts :: r, (ts, ty) :: acc)
        | none => let (r, acc) := typed f cs; (c :: r, acc)
    let (rhsT, typedVars) := typed (rhs.length + 1) rhs
    let candsOf (cs : List Chunk) := V.notions.filterMap fun n => (Notation.matchSlots n.name cs []).map fun a => ((n, a), [])
    -- (only where the words with the nouns are a notion of the vocabulary: otherwise they are
    -- read as before, `the maximum degree of a graph $G$` as a quantity of the article)
    let (rhs, typedVars) := if typedVars.isEmpty || (candsOf rhsT).isEmpty then (rhs, []) else (rhsT, typedVars)
    let cands := candsOf rhs
    let rec tysOf : Ty → List Ty
      | .fn a b => a :: tysOf b
      | _ => []
    let fits (na : Notion × List (List MTok)) : M Unit := do
      if typedVars.isEmpty then fail E.type
      let tys := tysOf na.1.ty
      for (ts, ty) in typedVars do
        match na.2.findIdx? (· == ts) with
        | some i => if tys.getD i .prop != ty then fail E.type
        | none => fail E.type
    match ← theMeaningBy (fun (na : Notion × List (List MTok)) => (na.1.ty, na.1.value)) (·.1.field) fits rhs cands true with
    | some ((n, args), _) => do
      -- each argument is a variable of the pattern, or a fixed value
      -- (`We write $NF$ for the derivative of $F$ in the direction $(\sqrt2-1,1)$.`)
      -- (a letter that is not in the pattern is a symbol of the article, a fixed value too:
      -- `We write $K$ for the circle with centre $O$ and radius $5$.`, `O` the origin)
      let fixedOf (a : List MTok) : M (Option (Tm × Ty)) := do
        let some m := Math.parseFormula a | fail E.unsupported
        let (v, vty) ← term F [] none m
        pure (some (v, vty))
      let fixedArgs ← args.mapM fun a => match Notation.varTok a with
        | some t =>
          if pat.any (·.tok == t) then pure none else do
            let st1 ← get
            -- (the symbol as the article's notations have it)
            let toks := Notation.rewriteAll st1.templates [{ tok := t, pos := 0, math := true }]
            let a' := (Math.simplify (toks.length + 1) toks).getD a
            tryCatch (fixedOf a') fun _ => do set st1; pure none
        | none => fixedOf a
      let tsAll := (args.zip fixedArgs).filterMap fun (a, c) => if c.isSome then none else Notation.varTok a
      -- (a variable in several arguments, `$M_n$` for the set of `$n\times n$` matrices: one
      -- argument of the notation)
      let ts := tsAll.eraseDups
      let rec argTys : Ty → List Ty
        | .fn a b => a :: argTys b
        | _ => []
      let tys := argTys n.ty
      let k := ts.length
      let varPos : List (Option Tok) := args.zip fixedArgs |>.map fun (a, c) => if c.isSome then none else Notation.varTok a
      -- (the type and domain of a variable: those of its first argument)
      let firstOf (v : Tok) : Nat := (varPos.findIdx? (· == some v)).getD 0
      let varTys : List Ty := ts.map fun v => tys.getD (firstOf v) .real
      let allDoms : List (Option Tm) := n.doms ++ List.replicate tys.length none
      -- (the domain of a variable speaks about the arguments before it, which the notation
      -- may fix (`We write $N_a$ for the integral mean of $f$ on $[0,a]$.`) or name in another
      -- order: they are put in, as the definition has them; a domain about a variable that
      -- comes later in the notation is left to the guard inside the value)
      let wholeVars := fixedArgs.all (·.isNone) && ts.length == tsAll.length
      let varDoms : List (Option Tm) := ts.zipIdx.map fun (v, j) =>
        let pos := firstOf v
        match allDoms.getD pos none with
        | none => none
        | some p =>
          if wholeVars then some p else
          let rs : List (Option Tm) := (List.range pos).map fun q =>
            match fixedArgs.getD q none, varPos.getD q none with
            | some (c, _), _ => some c
            | none, some t => match ts.idxOf? t with
              | some w => if w < j then some (.loc (j - w)) else none
              | none => none
            | none, none => none
          if rs.any (·.isNone) then none else
          let closed := (List.range (pos + 1)).foldl (fun b _ => Tm.lam .real .tt b) p
          some (Notation.betaApply closed (rs.filterMap id ++ [.loc 0]))
      -- (the domain of a fixed argument that speaks about variables before it, `the integral
      -- mean of $g$ on $[0,1]$` with `g` integrable on `[0,1]`: a condition on the last of
      -- them, which the definition then asks for, instead of a condition for every `g`)
      let varDoms : List (Option Tm) := if wholeVars then varDoms else
        (List.range args.length).foldl (fun (ds : List (Option Tm)) q =>
          match fixedArgs.getD q none, allDoms.getD q none with
          | some (cq, _), some pq =>
            let before := (List.range q).filterMap fun q' => (varPos.getD q' none).bind fun t => ts.idxOf? t
            match before.max? with
            | none => ds
            | some jStar =>
              let rs : List (Option Tm) := (List.range q).map fun q' =>
                match fixedArgs.getD q' none, varPos.getD q' none with
                | some (c, _), _ => some c
                | none, some t => (ts.idxOf? t).map fun w => .loc (jStar - w)
                | none, none => none
              if rs.any (·.isNone) then ds else
              let closed := (List.range (q + 1)).foldl (fun b _ => Tm.lam .real .tt b) pq
              let cond : Tm := .app (Notation.betaApply closed (rs.filterMap id ++ [cq])) cq
              let ty := varTys.getD jStar .real
              let extra : Tm := .lam ty .tt (Tm.shift 1 0 cond)
              ds.set jStar (some (match ds.getD jStar none with
                | some (.lam t d b) => .lam t d (.and b (Tm.shift 1 0 cond))
                | some other => .lam ty .tt (.and (.app (Tm.shift 1 0 other) (.loc 0)) (Tm.shift 1 0 cond))
                | none => extra))
          | _, _ => ds) varDoms
      -- the arguments in order: the pattern's variables as locals, the fixed values as given
      let rec place : List (Option Tok × Option (Tm × Ty)) → List Ty → List (Tm × Ty)
        | [], _ => []
        | (some v, none) :: cs, t :: tys => (.loc (k - 1 - (ts.idxOf v)), t) :: place cs tys
        | (_, some c) :: cs, _ :: tys => c :: place cs tys
        | (none, none) :: cs, _ :: tys => place cs tys
        | _, [] => []
      let (body, resTy) ← applyAll n.value n.ty n.doms (place (varPos.zip fixedArgs) tys)
      let body := if fixedArgs.all (·.isNone) && ts.length == tsAll.length then body else Notation.headBeta 64 body
      -- (the variables range over their domains, so that the definition is well defined
      -- where its uses are)
      let value := (varTys.zip varDoms).foldr (fun (t, d) b => Tm.lam t (if wholeVars then .tt else holdsAt d (.loc 0)) b) body
      let gty := varTys.foldr (fun t r => Ty.fn t r) resTy
      let pat' := Notation.items ts (pat.map (·.tok))
      let key := match Notation.symbolOf pat' with
        | some k => if st.globs.any (·.key == [92] ++ k) then key else k
        | none => key
      -- a notation that starts with a letter (`N\varphi`) is that letter
      let letter : Option Nat := match pat' with
        | .fixed (.mvar c) :: .slot _ :: _ => if st.globs.any (·.key == [c]) then none else some c
        | _ => none
      let gkey := match letter with | some c => [c] | none => [92] ++ key
      let whole := fixedArgs.all (·.isNone) && ts.length == tsAll.length
      -- (the notion's value is a function of more arguments than its phrase names, `the moment
      -- generating function of $f$` at `t`: their domains go with the definition, so that
      -- `M_f(t)` asks for the domain of `t` too)
      let moreDoms : List (Option Tm) := if whole then n.doms.drop varPos.length else []
      let i ← addGlob ⟨gkey, gty, varDoms ++ moreDoms, false, 1⟩ (if whole then n.value else value)
      let slots := (List.range ts.length).map TItem.slot
      let call : List TItem := if slots.isEmpty then [] else
        [.fixed (.msym 40)] ++ (slots.intersperse (.fixed (.msym 44))) ++ [.fixed (.msym 41)]
      push ⟨pat', .fixed (match letter with | some c => .mvar c | none => .cmd key) :: call, [], none⟩
      pure ([i], [])
    | none =>
      -- `the set|class of NOUNS`
      let rest ← match rhs with
        | .w a :: .w b :: r => if (a == w!"set" || a == w!"class") && b == w!"of" then pure r else fail E.noun (((wordsOf rhs).intersperse [32]).flatten)
        | _ => fail E.noun (((wordsOf rhs).intersperse [32]).flatten)
      let cands := V.nouns.filterMap fun n => match matchPhrase n.plural rest with
        | some (_, []) => some (n, [])
        | _ => none
      match ← theMeaning (fun (n : Noun) => (n.ty, n.pred)) (·.field) rest cands with
      | some (n, _) => do
        let pat' := pat.map (TItem.fixed ·.tok)
        let key := match Notation.symbolOf pat' with
          | some k => if st.globs.any (·.key == [92] ++ k) then key else k
          | none => key
        let i ← addGlob ⟨[92] ++ key, .fn n.ty .prop, [], false, 1⟩ n.pred
        push ⟨pat.map (TItem.fixed ·.tok), [.fixed (.cmd key)], [], none⟩
        pure ([i], [])
      | none => fail E.noun (((wordsOf rest).intersperse [32]).flatten)
  else
    let some repl0 := fs[1]? | fail E.unsupported
    -- (`if $φ$ and $ψ$`: both conditions, `φ\land ψ`)
    let repl : List PTok := (fs.drop 2).foldl (fun acc g =>
      acc ++ [(⟨.cmd w!"land", (g.head?.map (·.pos)).getD 0, true⟩ : PTok)] ++ g) repl0
    let tpl := Notation.template pat repl
    -- the variables it binds, other than its arguments
    let bound : List Codes := match (Math.simplify (repl.length + 1) repl).bind Math.parseDisplay with
      | some m => (boundIds 64 m).eraseDups
      | none => []
    let slots : List Tok := (tpl.pat.zip (pat.map (·.tok))).filterMap fun (i, t) =>
      match i with | .slot _ => some t | _ => none
    let binds : List Tok := (bound.filterMap fun n => match n with
      | [c] => some (Tok.mvar c)
      | 92 :: name => some (Tok.cmd name)
      | _ => none).filter (!slots.contains ·)
    let tpl := { tpl with binds }
    -- (`We write $x\star y$ for …`, `We write $x\preceq y$ if …`, of an operation or a
    -- relation symbol without a meaning of its own: a notation for the symbol between two
    -- terms, read where the formula grammar has read the terms, `SymMacro`)
    -- (a letter of the pattern that the right side does not name is a term too: `We write
    -- $a\ominus b$ for $r(b)$.`)
    let side (it : TItem) (other : Nat) : Option Nat := match it with
      | .slot k => some k
      | .fixed (.mvar _) => some (other + 1000)
      | _ => none
    let symMacro : Option SymMacro := match tpl.pat with
      | [l, .fixed (.cmd sym), r] =>
        let slotOf (it : TItem) : Nat := match it with | .slot k => k | _ => 0
        match side l (slotOf r), side r (slotOf l) with
        | some a, some b =>
        if a == b || l == r || !(Math.opSyms.contains sym || Math.relSyms.contains sym) then none else
        let name (k : Nat) : Codes := w!"@slot" ++ (Nat.toDigits 10 k).map Char.toNat
        let toks : List PTok := tpl.repl.map fun it => match it with
          | .fixed t => (⟨t, 0, true⟩ : PTok)
          | .slot k => ⟨.cmd (name k), 0, true⟩
        -- (not where the two terms would stand under a binder of the right side)
        let plain : Bool := !toks.any fun (p : PTok) => p.tok == .csym 123 || p.tok == .cmd w!"mapsto"
        (if !plain then none else (Math.simplify (toks.length + 1) toks).bind Math.parseFormula).map fun body =>
          { sym := [92] ++ sym, left := [92] ++ name a, right := [92] ++ name b, body }
        | _, _ => none
      | _ => none
    if let some c := symMacro then
      modify fun st => { st with symMacros := st.symMacros ++ [c] }
      return ([], [])
    match tpl.pat, tpl.repl with
    -- `We write $A\subset B$ if $A\subseteq B$`: one relation symbol for another, in
    -- place (the arguments are whatever stands on either side)
    | [.slot a, .fixed t, .slot b], [.slot a', .fixed t', .slot b'] =>
      if a == a' && b == b' && a != b then push { pat := [.fixed t], repl := [.fixed t'] }
      else push { tpl with repl := .fixed .lbrace :: tpl.repl ++ [.fixed .rbrace] }
    | _, _ => push { tpl with repl := .fixed .lbrace :: tpl.repl ++ [.fixed .rbrace] }
    pure ([], [])

end Compile

/-- Greek letters: names of variables. -/
def greekLetters : List Codes :=
  [w!"alpha", w!"beta", w!"gamma", w!"delta", w!"epsilon", w!"varepsilon", w!"zeta", w!"eta",
   w!"theta", w!"vartheta", w!"iota", w!"kappa", w!"lambda", w!"mu", w!"nu", w!"xi", w!"pi",
   w!"rho", w!"varrho", w!"sigma", w!"tau", w!"upsilon", w!"phi", w!"varphi", w!"chi", w!"psi",
   w!"omega", w!"Gamma", w!"Delta", w!"Theta", w!"Lambda", w!"Xi", w!"Sigma", w!"Phi", w!"Psi",
   w!"Omega", w!"ell"]

/-- The letters and Greek letters of the formulas of a sentence (`e` only where it is not
the base of a power). -/
def symbolsOf (ts : List PTok) : List Codes :=
  let rec go : List PTok → List Codes → List Codes
    | [], acc => acc
    | t :: rest, acc =>
      let add (n : Codes) := if acc.contains n then acc else n :: acc
      match t.tok with
      | .mvar c =>
        if !t.math then go rest acc
        else
          match rest with
          -- (`g_*` is a symbol of its own, not `g`)
          | ⟨.msym 95, _, _⟩ :: _ => go rest acc
          -- (`e^x` is the exponential, not a symbol `e`)
          | ⟨.msym 94, _, _⟩ :: _ => if c == 101 then go rest acc else go rest (add [c])
          | _ => go rest (add [c])
      | .cmd n =>
        if t.math && greekLetters.contains n then go rest (add ([92] ++ n)) else go rest acc
      | _ => go rest acc
  (go ts []).reverse

/-- The symbols a sentence introduces: the left sides of the formulas after `let`, `fix`,
`set`, `put`, `define`, `write`, `denote [by]`, `choose`, `take`, `consider`, `call` or
`where` (`Let $q$ denote the charge`, `define \[X=2U-1,\qquad Y=2V-1\]`), and a single
symbol named by the words before it (`the idempotent $e$`). -/
def introducedSymbols (ts : List PTok) : List Codes :=
  let intro := [w!"let", w!"fix", w!"set", w!"put", w!"define", w!"write", w!"denote", w!"denotes",
    w!"choose", w!"take", w!"consider", w!"call", w!"where", w!"given", w!"suppose", w!"assume"]
  -- words after which a formula is not named by the words before it
  let notName := [w!"of", w!"at", w!"in", w!"on", w!"to", w!"for", w!"by", w!"with", w!"from",
    w!"and", w!"or", w!"is", w!"are", w!"be", w!"was", w!"that", w!"then", w!"if", w!"when",
    w!"every", w!"all", w!"each", w!"any", w!"some", w!"no", w!"as", w!"than", w!"so", w!"hence",
    w!"thus", w!"since", w!"because", w!"over", w!"under", w!"into", w!"equals", w!"has", w!"have",
    w!"gives", w!"satisfies", w!"holds", w!"implies", w!"yields", w!"whenever", w!"unless", w!"not",
    w!"between", w!"through", w!"via", w!"along", w!"after", w!"before", w!"until", w!"while",
    w!"also", w!"only", w!"both", w!"either", w!"neither", w!"but", w!"whether", w!"which", w!"whose"]
  let isRel (t : Tok) : Bool := match t with
    | .msym c => c == 61 || c == 60 || c == 62 || c == 58
    | .cmd n => [w!"le", w!"ge", w!"leq", w!"geq", w!"in", w!"coloneqq", w!"sim", w!"subset",
        w!"subseteq", w!"ne", w!"neq", w!"to", w!"equiv", w!"approx", w!"mapsto"].contains n
    | _ => false
  -- the left sides of the parts of a formula (split at top-level `,` and `\qquad`)
  let rec lhs : List PTok → Int → Bool → List PTok → List PTok
    | [], _, _, acc => acc
    | t :: rest, d, done, acc =>
      let d' : Int := match t.tok with
        | .lbrace | .msym 40 | .msym 91 => d + 1
        | .rbrace | .msym 41 | .msym 93 => d - 1
        | _ => d
      if d == 0 && (t.tok == .msym 44 || t.tok == .cmd w!"qquad" || t.tok == .cmd w!"quad") then lhs rest d' false acc
      else if done then lhs rest d' true acc
      else if d == 0 && isRel t.tok then lhs rest d' true acc
      else lhs rest d' false (t :: acc)
  -- the symbols a formula introduces, given the two words before it (`cur` is reversed)
  let chunkSyms (ws : List Codes) (cur : List PTok) : List Codes :=
    if cur.isEmpty then [] else
    let chunk := cur.reverse
    let w1 := ws.headD []
    let w2 := (ws.drop 1).headD []
    if intro.contains w1 || intro.contains w2 then symbolsOf ((lhs chunk 0 false []).reverse)
    -- (`for every real $x$`: a variable of a binder, not an object)
    else if w1 != [] && !notName.contains w1 &&
        ![w!"every", w!"all", w!"each", w!"any"].contains w2 then
      -- a single symbol named by a noun (`the idempotent $e$`)
      let inner := chunk.filter fun p => match p.tok with | .mopen | .mclose => false | _ => true
      match inner with
      | [⟨.mvar c, _, _⟩] => [[c]]
      | [⟨.cmd n, _, _⟩] => if greekLetters.contains n then [[92] ++ n] else []
      | _ => []
    else []
  -- the chunks of formulas with the two words before each
  let rec go : List PTok → List Codes → List PTok → List Codes → List Codes
    | [], ws, cur, acc => acc ++ chunkSyms ws cur
    | t :: rest, ws, cur, acc =>
      if t.math then go rest ws (t :: cur) acc
      else
        let acc := acc ++ chunkSyms ws cur
        match t.tok with
        | .word w => go rest ((Grammar.lower w :: ws).take 2) [] acc
        | _ => go rest ws [] acc
  go ts [] [] []

/-- The state of the compiler between sentences. -/
structure CState where
  st : St
  /-- Index of the next sentence. -/
  idx : Nat := 0
  /-- Outcomes of the sentences read so far, latest first. -/
  outcomesRev : List Outcome := []
  proofs : List ProofInfo := []
  /-- An article-wide log convention incompatible with the natural logarithm. -/
  logConflict : Bool := false
  deriving Inhabited, Lean.ToExpr

/-- The sentence with `, that is,` turned into `; that is,`: no longer read through its
formal restatement. -/
def noThatIs (s : Sentence) : Sentence :=
  let rec go : List PTok → List PTok
    | a :: b :: c :: rest =>
      if a.tok == .punct 44 && b.tok == .word w!"that" && c.tok == .word w!"is"
      then { a with tok := .punct 59 } :: go (b :: c :: rest) else a :: go (b :: c :: rest)
    | l => l
  { s with toks := go s.toks }

/-- Environment index of each result, by label (for proofs that name their result). -/
def envTable (ss : List Sentence) : List (Codes × Nat) :=
  (ss.filterMap fun s => match s.ctx.kind with
    | .result _ => some (s.ctx.key, s.ctx.env)
    | _ => none) ++
  -- (the sets that a result has as the domain or the codomain of a map, each with the
  -- result: `compileOne` binds the domain of such a set where the result binds the set, so
  -- that what is bound in the set before the map is an element of the domain. The key is
  -- no label)
  (ss.flatMap fun s => match s.ctx.kind with
    | .result _ => (Notation.domainLetters s.toks).map fun g => (Notation.domainKey g, s.ctx.env)
    | _ => [])

/-! ## Verbs of the vocabulary

A modifier of the vocabulary whose words begin with a participle (`vanishing at $v$`,
`containing the isomorphisms`), with `with` (`with good reduction over $v$`) or with a verb
(`commutes with $v$`) is also said with the verb: `$f$ vanishes at $x$`, `$W$ has good
reduction over $R$`, `$f$ and $g$ vanish at $x$`, `$f$ does not vanish at $x$`, `a function that
vanishes at $x$`. The verb stands for `is` and the words of the modifier, and the sentence is
read with them. Only a sentence that has no reading as it is written is read so, so a verb
with a meaning of its own in the grammar keeps it. -/

namespace VerbForms

def word? (p : PTok) : Option Codes :=
  if p.math then none else match p.tok with | .word w => some (Grammar.lower w) | _ => none

/-- The forms of `w` after `is` on `-ing`, where `w` is the form after a singular subject
(`base` false: `vanishes`) or after `to` (`vanish`). -/
def ingsOf (base : Bool) (w : Codes) : List Codes :=
  (if base then [w] else Compile.verbBases w).flatMap fun b => (Compile.verbParticiples b).2

/-- The first words of a modifier that the verb `w` says: its forms on `-ing`, the form
after a singular subject, and `with` for `has`. -/
def headsOf (base : Bool) (w : Codes) : List Codes :=
  if w == (if base then w!"have" else w!"has") then [w!"with"] else
  ingsOf base w ++ [if base then Compile.verbThird w else w]

def isLy (w : Codes) : Bool := w.length > 3 && w.drop (w.length - 2) == w!"ly"

/-- The tokens after the words and formulas of a phrase, where these stand at the head. -/
def matchTail : Phrase → List PTok → Option (List PTok)
  | [], ts => some ts
  | .w w :: ph, t :: ts => if word? t == some w then matchTail ph ts else none
  | .v :: ph, t :: ts => if t.tok == .mopen then matchTail ph ((ts.dropWhile (·.tok != .mclose)).drop 1) else none
  | _, _ => none

/-- The verb at the head of the tokens: whether it is negated, whether it has the form after
`to`, its adverbs, the verb, and the tokens after it. -/
def verbAt (ts : List PTok) : Option (Bool × Bool × List PTok × PTok × List PTok) :=
  let adverbs (neg base : Bool) (ts : List PTok) : Option (Bool × Bool × List PTok × PTok × List PTok) :=
    match ts with
    | a :: v :: rest => match word? a, word? v with
      | some wa, some _ => if isLy wa then some (neg, base, [a], v, rest) else some (neg, base, [], a, v :: rest)
      | some _, none => some (neg, base, [], a, v :: rest)
      | none, _ => none
    | [a] => if (word? a).isSome then some (neg, base, [], a, []) else none
    | [] => none
  match ts with
  | d :: n :: rest =>
    if (word? d == some w!"does" || word? d == some w!"do") && word? n == some w!"not" then adverbs true true rest
    else adverbs false false ts
  | _ => adverbs false false ts

/-- May a verb stand after this token: after a formula, `that`, `which`, or `and` (`but`, `or`)
before a second verb of the same subject? -/
def opens (p : PTok) : Bool :=
  p.tok == .mclose || (match word? p with
    | some w => [w!"that", w!"which", w!"and", w!"but", w!"or"].contains w
    | none => false)

/-- The first word of the modifier that the verb `v` says, after the adverbs `adv` and before
the tokens `rest`, with the number of tokens that the modifier has there: the longest of the
phrases `phs` whose first word is a form of the verb. None where they differ in it. -/
def said (phs : List Phrase) (base : Bool) (adv : List PTok) (v : PTok) (rest : List PTok) : Option (Codes × Nat) :=
  let hs := headsOf base ((word? v).getD [])
  let aw := (adv.filterMap word?).map PItem.w
  let found : List (Codes × Nat) := phs.filterMap fun ph =>
    if ph.take aw.length != aw then none else
    match ph.drop aw.length with
    | .w h :: tail => if hs.contains h then (matchTail tail rest).map fun r => (h, rest.length - r.length) else none
    | _ => none
  match (found.map (·.1)).eraseDups with
  | [h] => some (h, found.foldl (fun n e => max n e.2) 0)
  | _ => none

/-- The tokens with each verb that says a modifier of `phs` replaced by `is` (`are` after a
plural subject) and the words of the modifier. `$f$ and $g$ vanish at $x$` is said of each:
`$f$ is vanishing at $x$ and $g$ is vanishing at $x$`. A plural with `not` (`$f$ and $g$ do not
vanish at $x$`) does not say whether neither does or not both, and is not read. -/
def rewrite (phs : List Phrase) : Nat → Option PTok → List PTok → List PTok
  | 0, _, ts => ts
  | _ + 1, _, [] => []
  | f + 1, prev, t :: ts =>
    let W (v : PTok) (x : Codes) : PTok := ⟨.word x, v.pos, false⟩
    -- (`$f$ and $g$ VERB …`)
    let both : Option (List PTok × List PTok) :=
      if t.tok != .mopen then none else
      let x := ts.takeWhile (·.tok != .mclose)
      match ts.drop x.length with
      | c :: a :: o :: r =>
        if word? a != some w!"and" || o.tok != .mopen || (prev.any fun p => p.tok == .punct 44) then none else
        let y := r.takeWhile (·.tok != .mclose)
        match r.drop y.length with
        | c' :: r' => match verbAt r' with
          | some (false, _, adv, v, rest) => (said phs true adv v rest).map fun (h, n) =>
            let says := [W v w!"is"] ++ adv ++ [W v h] ++ rest.take n
            (([t] ++ x ++ [c]) ++ says ++ [a, o] ++ y ++ [c'] ++ says, rest.drop n)
          | _ => none
        | _ => none
      | _ => none
    if let some (new, rest) := both then new ++ rewrite phs f none rest else
    let here : Option (List PTok × PTok × List PTok) :=
      if !(prev.any opens) then none else
      match verbAt (t :: ts) with
      | none => none
      | some (neg, base, adv, v, rest) =>
        let out (be h : Codes) : List PTok × PTok × List PTok :=
          ([W v be] ++ (if neg then [W v w!"not"] else []) ++ adv ++ [W v h], W v h, rest)
        if base then (if word? t == some w!"do" then none else (said phs true adv v rest).map fun (h, _) => out w!"is" h)
        else match said phs false adv v rest with
          | some (h, _) => some (out w!"is" h)
          | none => (said phs true adv v rest).map fun (h, _) => out w!"are" h
    match here with
    | some (new, last, rest) => new ++ rewrite phs f (some last) rest
    | none => t :: rewrite phs f (some t) ts

/-- The verbs of a sentence that may say a modifier: the words that stand where a verb can. -/
def verbsIn : Option PTok → List PTok → List Codes
  | _, [] => []
  | prev, t :: ts =>
    (if prev.any opens then match verbAt (t :: ts) with
      | some (_, _, _, v, _) => (word? v).toList
      | none => [] else []) ++ verbsIn (some t) ts

/-- The sentence with its verbs as words of modifiers of `V`, where it has such a verb. -/
def read (V : Vocab) (ts : List PTok) : Option (List PTok) :=
  let heads := ((verbsIn none ts).eraseDups.flatMap fun w => headsOf false w ++ headsOf true w).eraseDups
  if heads.isEmpty then none else
  let mayBe (ph : Phrase) : Bool := match ph with
    | .w a :: .w b :: _ => heads.contains a || (isLy a && heads.contains b)
    | .w a :: _ => heads.contains a
    | _ => false
  let phs := (((V.mods ++ V.generic.mods).filter fun m => !m.prenominal && mayBe m.phrase).map (·.phrase)).eraseDups
  let phs := phs ++ (V.generic.kindMods.filter fun m => mayBe m.phrase).map (·.phrase)
  if phs.isEmpty then none else
  let out := rewrite phs (ts.length + 1) none ts
  if out == ts then none else some out

end VerbForms

/-! ## Categories of the vocabulary

`the category of topological spaces`, `the category of cochain complexes in $C$`: a category whose
objects are of a sort of the vocabulary, where a type of the article can stand (`a functor $F$ from
the category of groups to $C$`). The phrase is written as a name in a formula
(`Elab.categoryName`). Only of a sentence that has no other reading, so that the phrases of the
vocabulary that contain these words (`the Zariski topology on the category of schemes`) stay what
they are. -/

namespace CategoryNames

/-- The words of the category of the sort of the noun `n`, and those of its complement, where the
noun says nothing but the sort: `topological spaces` (of `object of the category of topological
spaces`), or the plural of the noun (`schemes`, `cochain complexes`, with `in`). -/
def wordsOf (n : Noun) : Option (List Codes × Option (List Codes)) :=
  let ws (p : Phrase) : Option (List Codes) := p.mapM fun i => match i with | .w w => some w | _ => none
  let plain : Bool := match n.pred with | .lam _ .tt .tt => true | _ => false
  let arg : Option (Option (List Codes)) := match n.arg, n.arg2 with
    | none, none => some none
    | some (a, _, _), none => some (some a)
    | _, _ => none
  if !plain then none else
  (ws n.sing).bind fun s => (ws n.plural).bind fun p => arg.map fun a =>
    if s.take 4 == [w!"object", w!"of", w!"the", w!"category"] then (s.drop 5, a) else (p, a)

/-- The categories of the vocabulary: words, the words before the complement, the constructor. -/
def table (V : Vocab) (cat : List Nat) : List (List Codes × Option (List Codes) × Nat) :=
  (V.nouns ++ V.generic.nouns).filterMap fun n =>
    let k? : Option Nat := match n.ty with
      | .tcon k => some k
      | .tapp (.tcon k) (.par 0) => some k
      | _ => none
    k?.bind fun k => if !Elab.isCategorySort V cat k then none else
      (wordsOf n).bind fun (ws, a) =>
        -- (a sort of a type needs its complement)
        if (match n.ty with | .tcon _ => a.isSome | _ => a.isNone) then none else some (ws, a, k)

/-- The tokens after the words `ws`, where these stand at the head. -/
def after : List Codes → List PTok → Option (List PTok)
  | [], ts => some ts
  | w :: ws, t :: ts => if VerbForms.word? t == some w then after ws ts else none
  | _, _ => none

/-- The name of the category whose words stand at the head of the tokens, with the tokens after
them: the longest words of the table, none where two sorts have these. -/
def at_ (tbl : List (List Codes × Option (List Codes) × Nat)) (ts : List PTok) : Option (Codes × List PTok) :=
  let found : List (Nat × Codes × List PTok) := tbl.filterMap fun (ws, a, k) => (after ws ts).bind fun r =>
    match a with
    | none => some (ws.length, Elab.categoryName k none, r)
    | some a => (after a r).bind fun r => match r with
      | o :: x :: c :: r => if o.tok == .mopen && c.tok == .mclose then
          (match x.tok with
            | .mvar v => some (ws.length, Elab.categoryName k (some [v]), r)
            | _ => none) else none
      | _ => none
  let m := found.foldl (fun m e => max m e.1) 0
  let best := found.filter (·.1 == m)
  match best with
  | (_, n, r) :: rest => if rest.all (·.2.1 == n) then some (n, r) else none
  | [] => none

def rewrite (tbl : List (List Codes × Option (List Codes) × Nat)) : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    match after [w!"the", w!"category", w!"of"] (t :: ts) with
    | none => t :: rewrite tbl f ts
    | some r => match at_ tbl r with
      | some (n, r) => [⟨.mopen, t.pos, true⟩, ⟨.cmd (n.drop 1), t.pos, true⟩, ⟨.mclose, t.pos, true⟩] ++ rewrite tbl f r
      | none => t :: rewrite tbl f ts

/-- The finding about a functor whose end is a category that is no name of the vocabulary (`a functor
from the category of finite groups to $C$`), of the tokens that `read` has rewritten. -/
def unknown (ts : List PTok) : Option Codes :=
  if !(ts.any fun t => VerbForms.word? t == some w!"functor" || VerbForms.word? t == some w!"functors") then none else
  let rec go : List PTok → Option Codes
    | [] => none
    | t :: rest =>
      if VerbForms.word? t == some w!"from" || VerbForms.word? t == some w!"to" then
        match after [w!"the", w!"category", w!"of"] rest with
        | some r =>
          let ws := ((r.takeWhile fun p => !p.math && (match VerbForms.word? p with
            | some w => !([w!"to", w!"and", w!"with", w!"that", w!"which", w!"such"].contains w)
            | none => false)).filterMap VerbForms.word?)
          some (w!"`the category of " ++ (ws.intersperse [32]).flatten ++ w!"` names no category of the vocabulary that can be an end of a functor: the glossary lists them (`object of the category of`); or let the end be a category of the article (Let $C$ be a category)")
        | none => go rest
      else go rest
  go ts

/-- The sentence with the categories of `V` that it names as names in formulas, where it has one. -/
def read (V : Vocab) (cat : List Nat) (ts : List PTok) : Option (List PTok) :=
  if !(ts.any fun t => VerbForms.word? t == some w!"category") then none else
  let out := rewrite (table V cat) (ts.length + 1) ts
  if out == ts then none else some out

end CategoryNames

/-! ## Freer wordings

A sentence that has no reading as it stands is read through sentences of the forms above
that say the same: a definition inside a sentence of prose (`…, if $C^\top(u,v)\coloneqq
C(v,u)$ denotes the transpose of $C$, then …`), definitions after a colon and after
`, where` (`… indexed by $w\in[0,1]$: let $A_w$ be …, where \[T_w(x)\coloneqq…\]`), and
a definition about a letter that an earlier definition introduced (`For a copula $C$, …`). -/

namespace Flex


/-- The letters of a formula before its first relation sign. -/
def headVars (seg : List PTok) : List Tok :=
  let isRel (t : Tok) : Bool := match t with
    | .msym c => c == 61 | .cmd n => [w!"coloneqq", w!"in", w!"le", w!"ge", w!"to"].contains n | _ => false
  (seg.takeWhile (fun p => !isRel p.tok)).filterMap fun p => match p.tok with
    | .mvar c => some (.mvar c)
    | _ => none

/-- The introduction `For a copula $C$,` or `For $w\in[0,1]$,` that a sentence starts with. -/
def forPrefix (ts : List PTok) : Option (List PTok) :=
  match ts with
  | t :: rest =>
    if isW t w!"for" then
      let pre := rest.takeWhile (fun p => !isP p 44)
      if pre.length == rest.length || pre.any (fun p => isP p 46 || isP p 58 || (match p.tok with | .begin _ => true | _ => false)) then none
      else if !pre.any (fun p => p.tok == .mopen) then none
      else some (t :: pre ++ [comma t.pos])
    else none
  | [] => none

/-- The letters an introduction introduces. -/
def prefixVars (pre : List PTok) : List Tok :=
  ((segs pre).filter (·.1)).flatMap fun s => headVars s.2

/-- The latest introduction of one of the letters `vs`. -/
def stickyFor (pres : List (List PTok)) (vs : List Tok) : List PTok :=
  match pres.find? (fun pre => (prefixVars pre).any vs.contains) with
  | some pre => pre
  | none => []

/-- The latest introduction of a letter of `vs`, or else of `ws`. -/
def stickyFor2 (pres : List (List PTok)) (vs ws : List Tok) : List PTok :=
  let p := stickyFor pres vs
  if p.isEmpty then stickyFor pres ws else p

def startsDef (ts : List PTok) : Bool :=
  match ts with
  | t :: u :: _ => isWs t [w!"let", w!"set", w!"define", w!"put"] ||
      (isW t w!"we" && isWs u [w!"set", w!"define", w!"put", w!"let", w!"write"])
  | [t] => isWs t [w!"let", w!"set", w!"define", w!"put"]
  | [] => false

/-- Split at the words `and let`, `and set`, `and define`, `and put` between formulas. -/
def andParts : List PTok → List PTok → List (List PTok)
  | [], cur => [cur.reverse]
  | t :: rest, cur =>
    match rest with
    | u :: _ =>
      if isW t w!"and" && isWs u [w!"let", w!"set", w!"define", w!"put"] && !cur.isEmpty then
        cur.reverse :: andParts rest []
      else andParts rest (t :: cur)
    | [] => andParts rest (t :: cur)

/-- Words that do not change what a definition says: `the coupling` before the formula
after `associated with`, a reference `from Section 2`. -/
def tidy : List PTok → List PTok
  | a :: b :: c :: d :: e :: rest =>
    if isW a w!"associated" && isW b w!"with" && isW c w!"the" && (match d.tok with | .word _ => !d.math | _ => false) && e.tok == .mopen then
      a :: b :: tidy (e :: rest)
    else if isWs a [w!"from", w!"in", w!"of"] && isWs b [w!"section", w!"lemma", w!"theorem", w!"proposition", w!"corollary", w!"equation", w!"appendix"]
        && (match c.tok with | .ref _ _ => true | _ => false) then tidy (d :: e :: rest)
    else a :: tidy (b :: c :: d :: e :: rest)
  | a :: b :: c :: rest =>
    if isWs a [w!"from", w!"in", w!"of"] && isWs b [w!"section", w!"lemma", w!"theorem", w!"proposition", w!"corollary", w!"equation", w!"appendix"]
        && (match c.tok with | .ref _ _ => true | _ => false) then tidy rest
    else a :: tidy (b :: c :: rest)
  | ts => ts

/-- The definitions in the rows of an aligned display that says more beside them
(`z_-(x)&\coloneqq…,&\quad\text{with probability }&…`). -/
def rowDefs (d : List PTok) : List (List PTok) :=
  if !d.any (fun p => p.tok == .begin w!"aligned") then [] else
  let body := d.filter fun p => match p.tok with | .begin _ | .finish _ | .ref _ _ => false | _ => true
  let rec rows : List PTok → List PTok → List (List PTok)
    | [], cur => [cur.reverse]
    | t :: rest, cur => if t.tok == .csym 92 then cur.reverse :: rows rest [] else rows rest (t :: cur)
  let clean (r : List PTok) : Option (List PTok) :=
    let r : List PTok := r.filter (fun p => p.tok != .msym 38)
    -- (an optional argument of the row break: `\\[0.4ex]`)
    let r : List PTok := match r with
      | o :: r' => if o.tok == .msym 91 then (r'.dropWhile (·.tok != .msym 93)).drop 1 else r
      | [] => r
    let r : List PTok := r.takeWhile fun p => !(p.tok == .cmd w!"quad" || p.tok == .cmd w!"qquad" || p.tok == .cmd w!"text")
    let r : List PTok := match r.getLast? with
      | some l => if l.tok == .msym 44 || l.tok == .msym 46 then dropLast r else r
      | none => r
    if hasDef r then some r else none
  let all := rows body []
  if all.length < 2 then [] else all.filterMap clean

/-- The name in the words before a formula (`the survival copula`, `Spearman's rho,`):
the words from the nearest `the` on, or else up to three words of which the first is
capitalized. The words are given latest first. -/
def nameBefore (rev : List PTok) : List PTok :=
  let rev := match rev with | c :: r => if isP c 44 then r else rev | [] => rev
  let run : List PTok := rev.takeWhile fun p => match p.tok with | .word _ => !p.math | _ => false
  let upTo : List PTok := run.takeWhile (fun p => !isW p w!"the")
  if upTo.length < run.length then (if upTo.isEmpty || upTo.length > 4 then [] else upTo.reverse)
  else
    let cap (p : PTok) : Bool := match p.tok with
      | .word (c :: _) => 65 ≤ c && c ≤ 90
      | _ => false
    match (run.take 3).reverse with
    | a :: r => if cap a && !r.isEmpty && !r.any cap then a :: r
        else (match r with | b :: r' => if cap b && !r'.isEmpty then b :: r' else [] | [] => [])
    | [] => []

/-- The name in the words after a formula (`denotes the transpose of $C$`). -/
def nameAfter (rest : List PTok) : List PTok :=
  match rest with
  | d :: t :: more =>
    if isWs d [w!"denotes", w!"denote"] && isW t w!"the" then
      let nm := more.takeWhile (fun p => !isP p 44 && !(match p.tok with | .begin _ => true | _ => false))
      if nm.isEmpty then [] else t :: nm
    else []
  | _ => []

/-- A formula `f(x)=…` that defines the symbol `f`, which no definition has introduced. -/
def freshEq (known : List Codes) (d : List PTok) : Bool :=
  let inner := d.filter fun p => match p.tok with
    | .begin _ | .finish _ | .ref _ _ | .mopen | .mclose => false | _ => true
  match inner with
  | h :: o :: rest =>
    let key : Codes := match h.tok with | .cmd n => 92 :: n | .mvar c => [c] | _ => []
    let args := rest.takeWhile (fun p => p.tok != .msym 41)
    !key.isEmpty && o.tok == .msym 40 && !known.contains key &&
      args.all (fun p => match p.tok with | .mvar _ | .msym 44 => true | _ => false) &&
      ((rest.drop (args.length + 1)).head?.map (·.tok)) == some (.msym 61)
  | _ => false

/-- `for the function $\Phi$ in (3)`: the reference to a symbol that is defined. -/
def tidyRef : List PTok → List PTok
  | a :: b :: c :: rest =>
    if isW a w!"for" && isW b w!"the" && isWs c [w!"function", w!"map", w!"constant", w!"functions"] then
      match segs rest with
      | (true, m) :: (false, ws) :: more =>
        (match ws with
         | i :: r :: ws' =>
           if m.length == 3 && isWs i [w!"in", w!"from", w!"of"] && (match r.tok with | .ref _ _ => true | _ => false) then
             ws' ++ unsegs more
           else a :: tidyRef (b :: c :: rest)
         | _ => a :: tidyRef (b :: c :: rest))
      | _ => a :: tidyRef (b :: c :: rest)
    else a :: tidyRef (b :: c :: rest)
  | ts => ts

/-- Apply the functionals of a formula (the defined symbols that have no argument) to `x`:
`\nu-\rho` at `C` is `\nu(C)-\rho(C)`. -/
def applyTo (fns : List Codes) (x : List PTok) : List PTok → List PTok
  | [] => []
  | t :: rest =>
    let applied := match rest with
      | u :: _ => u.tok == .msym 40 || u.tok == .msym 95 || u.tok == .msym 94
      | [] => false
    if !(symKey t).isEmpty && fns.contains (symKey t) && !applied then
      t :: ⟨.msym 40, t.pos, true⟩ :: x ++ ⟨.msym 41, t.pos, true⟩ :: applyTo fns x rest
    else t :: applyTo fns x rest

/-- Split a formula at its first `=` outside brackets. -/
def splitEq : List PTok → Nat → List PTok → Option (List PTok × List PTok)
  | [], _, _ => none
  | t :: rest, d, acc =>
    if d == 0 && t.tok == .msym 61 then some (acc.reverse, rest)
    else
      let d' := match t.tok with
        | .lbrace | .msym 40 | .msym 91 => d + 1
        | .rbrace | .msym 41 | .msym 93 => d - 1
        | _ => d
      splitEq rest d' (t :: acc)

/-- Split a formula at its commas outside brackets. -/
def splitCommas : List PTok → Nat → List PTok → List (List PTok)
  | [], _, acc => [acc.reverse]
  | t :: rest, d, acc =>
    if d == 0 && t.tok == .msym 44 then acc.reverse :: splitCommas rest d []
    else
      let d' := match t.tok with
        | .lbrace | .msym 40 | .msym 91 => d + 1
        | .rbrace | .msym 41 | .msym 93 => d - 1
        | _ => d
      splitCommas rest d' (t :: acc)

/-- The operation with the key `key` at `x`: `\widehat{x}`, `x^\top`. -/
def applyOp (key : Codes) (x : List PTok) : Option (List PTok) :=
  match Leanify.lex [] ([36] ++ key ++ [36]) with
  | some ks =>
    let k := (inner ks).map fun p => { p with math := true }
    match key with
    | 92 :: _ => some (k ++ [⟨.lbrace, 0, true⟩] ++ x ++ [⟨.rbrace, 0, true⟩])
    | 94 :: _ => some (x ++ k)
    | _ => none
  | none => none

def wordsOf (ts : List PTok) : List Codes := ts.filterMap fun p => match p.tok with
  | .word w => if p.math then none else some (Grammar.lower w)
  | .punct 44 => some [44]
  | _ => none

/-- `The maximum $\nu-\rho=\frac14$ is attained only by $D_{1/2}$, which has $\rho=0$.`,
`the maximum $a$ of $\nu-\eta$ is attained only by $A$, at which $(\eta,\nu)=(e,n)$, and the
minimum $-a$ only by $A^\top$`, `… only by its survival copula`: the sentences `The maximum
$e=v$ is attained only by $x$.` and the values at `x`. With the object, for `its` in the
next sentence. -/
def attained (fns : List Codes) (ops : List (List Codes × Codes)) (it : List PTok) (toks : List PTok) :
    Option (List (List PTok) × List PTok) :=
  let pos := (toks.head?.map (·.pos)).getD 0
  let body := match toks.getLast? with
    | some l => if isP l 46 then dropLast toks else toks
    | none => toks
  -- (`Both constants are sharp: …`)
  let body :=
    let head := body.takeWhile (fun p => !isP p 58)
    if head.length == body.length || head.any (fun p => p.math) then body else body.drop (head.length + 1)
  let m (ts : List PTok) : List PTok := [⟨.mopen, pos, true⟩] ++ ts ++ [⟨.mclose, pos, true⟩]
  let eq : PTok := ⟨.msym 61, pos, true⟩
  -- (the form `The maximum $e=v$ is attained only by $x$.`)
  let iffSent (mx : Codes) (e v x : List PTok) : List PTok :=
    [W pos w!"The", W pos mx] ++ m (e ++ [eq] ++ v) ++
      [W pos w!"is", W pos w!"attained", W pos w!"only", W pos w!"by"] ++ m x ++ [period pos]
  -- the object after `only by`
  let object (ws : List Codes) (rest : List (Bool × List PTok)) : Option (List PTok × List (Bool × List PTok)) :=
    if ws.isEmpty then
      match rest with
      | (true, x) :: more => some (inner x, more)
      | _ => none
    else
      match ws with
      | i :: name =>
        if i == w!"its" && !it.isEmpty then
          (ops.lookup name).bind fun key => (applyOp key it).map (·, rest)
        else none
      | [] => none
  let isMax (w : Codes) : Bool := w == w!"maximum" || w == w!"minimum"
  let headForm : Option (Codes × List PTok × List PTok × List Codes × List (Bool × List PTok)) :=
    match segs body with
    | (false, w1) :: (true, f1) :: (false, w2) :: rest =>
      (match wordsOf w1 with
       | [t, mx] =>
         if t == w!"the" && isMax mx then
           let ws2 := wordsOf w2
           if ws2.take 4 == [w!"is", w!"attained", w!"only", w!"by"] then
             (splitEq (inner f1) 0 []).map fun (e, v) => (mx, e, v, ws2.drop 4, rest)
           else if ws2 == [w!"of"] then
             match rest with
             | (true, f2) :: (false, w3) :: rest' =>
               let ws3 := wordsOf w3
               if ws3.take 4 == [w!"is", w!"attained", w!"only", w!"by"] then
                 some (mx, inner f2, inner f1, ws3.drop 4, rest')
               else none
             | _ => none
           else none
         else none
       | _ => none)
    | _ => none
  match headForm with
  | none => none
  | some (mx, e, v, ws, rest) =>
    -- (the words after `by` up to a comma name the object; the rest starts the tail)
    let nameWs := ws.takeWhile (· != [44])
    let tailWs := ws.drop nameWs.length
    match object nameWs rest with
    | none => none
    | some (x, rest) =>
      let first := iffSent mx e v x
      let more (x : List PTok) (f : List PTok) : Option (List PTok) :=
        -- `$\rho=0$`, `$(\eta,\nu)=(a,b)$`
        (splitEq (inner f) 0 []).bind fun (l, r) =>
          let strip (ts : List PTok) : List PTok := match ts with
            | o :: r => if o.tok == .msym 40 then dropLast r else ts
            | [] => ts
          let ls := splitCommas (strip l) 0 []
          let rs := if ls.length == 1 then [r] else splitCommas (strip r) 0 []
          if ls.length != rs.length then none else
          let eqs := (ls.zip rs).map fun (a, b) => m (applyTo fns x a ++ [eq] ++ b)
          let joined := eqs.foldl (fun acc q => if acc.isEmpty then q else acc ++ [W pos w!"and"] ++ q) []
          some ([W pos w!"Moreover", comma pos] ++ joined ++ [period pos])
      -- the tail: the words before each further formula
      let rec tail : Nat → List Codes → List (Bool × List PTok) → List PTok → Option (List (List PTok) × List PTok)
        | 0, _, _, _ => none
        | _, [], [], x => some ([], x)
        | f + 1, ws, (true, g) :: rest, x =>
          if ws == [[44], w!"which", w!"has"] || ws == [[44], w!"at", w!"which"] then
            match rest with
            | (false, w') :: rest' => (more x g).bind fun s => (tail f (wordsOf w') rest' x).map fun (ss, y) => (s :: ss, y)
            | [] => (more x g).map fun s => ([s], x)
            | _ => none
          else if ws.take 3 == [[44], w!"and", w!"the"] && ws.length == 4 && isMax (ws.getD 3 []) then
            match rest with
            | (false, w') :: rest' =>
              let ws' := wordsOf w'
              if ws'.take 2 == [w!"only", w!"by"] then
                let nameWs := (ws'.drop 2).takeWhile (· != [44])
                match object nameWs rest' with
                | some (y, rest'') =>
                  (tail f ((ws'.drop 2).drop nameWs.length) rest'' y).map fun (ss, z) => (iffSent (ws.getD 3 []) e (inner g) y :: ss, z)
                | none => none
              else none
            | _ => none
          else none
        | _, _, _, _ => none
      match rest with
      | [] => if tailWs.isEmpty then some ([first], x) else none
      | (false, w') :: rest' =>
        if tailWs.isEmpty then (tail (rest.length + 2) (wordsOf w') rest' x).map fun (ss, y) => (first :: ss, y) else none
      | _ => (tail (rest.length + 2) tailWs rest x).map fun (ss, y) => (first :: ss, y)

/-- Words after the definitions of a sentence with which it says more about them
(`… $y\coloneqq x^2+1$ satisfies $y>1$`, `… is positive`); `is called`, `is denoted` name. -/
def claimAfter : List PTok → Bool
  | [] => false
  | p :: rest =>
    (isWs p [w!"satisfies", w!"satisfy", w!"holds", w!"hold", w!"has", w!"have", w!"if", w!"iff",
        w!"whenever", w!"exceeds", w!"equals", w!"lies", w!"belongs", w!"converges", w!"tends"] ||
      (isWs p [w!"is", w!"are"] && !(match rest.head? with
        | some n => isWs n [w!"called", w!"denoted", w!"known", w!"referred", w!"said", w!"defined"]
        | none => false))) || claimAfter rest

/-- In a result or a proof, a sentence says more than its definitions if it has a formula
that defines nothing (`Then $y>1$ for the number $y\coloneqq …$`) or words after its last
definition that say something about it (`claimAfter`): it is then not read as its
definitions alone, which would drop its claim. -/
def saysMore (known : List Codes) (p : List PTok) : Bool :=
  let isDef (m : Bool) (d : List PTok) : Bool := m && (hasDef d || freshEq known d)
  let sp := segs p
  sp.any (fun (m, d) => m && !isDef m d) ||
    claimAfter ((sp.reverse.takeWhile fun (m, d) => !isDef m d).reverse.flatMap (·.2))

/-- The sentences that an unread sentence is read through: without (`sticky = false`) or
with the latest introductions of the letters of its definitions, and with (`named`) or
without the names that the words around a definition give it. In a result or a proof
(`strict`), not a sentence that says more than its definitions (`saysMore`). -/
def expand (known : List Codes) (pres : List (List PTok)) (sticky named : Bool) (toks : List PTok)
    (strict : Bool := false) : Option (List (List PTok)) :=
  let pos := (toks.head?.map (·.pos)).getD 0
  let body := match toks.getLast? with
    | some l => if isP l 46 then dropLast toks else toks
    | none => toks
  let body := tidyRef (tidy body)
  -- the introduction the sentence starts with (`For $w\in[0,1]$, …`); `For $(U,V)\sim C$,`
  -- introduces no letter of a definition
  let (pre0, body) : List PTok × List PTok :=
    match forPrefix body with
    | some p =>
      if p.any (fun t => t.tok == .cmd w!"sim") then ([], body.drop p.length)
      else (p, body.drop p.length)
    | none => ([], body)
  -- after a colon: the definitions the words before it announce
  let (pre, tail) : List PTok × List PTok :=
    let head := body.takeWhile (fun p => !isP p 58)
    if head.length == body.length then (pre0, body) else
    let rest := body.drop (head.length + 1)
    match (segs head).getLast? with
    | some (true, m) =>
      if m.any (fun p => p.tok == .cmd w!"in") then (W pos w!"For" :: m ++ [comma pos], rest)
      else (pre0, body)
    | _ => (pre0, body)
  -- `…, where DISPLAY`
  let ss := segs tail
  let (main, whereDefs) : List PTok × List (List PTok) :=
    match ss.reverse with
    | (true, d) :: (false, ws) :: before =>
      (match ws.reverse with
       | w :: c :: wsr =>
         if isW w w!"where" && isP c 44 && hasDef d then (unsegs before.reverse ++ wsr.reverse, [d])
         else (tail, [])
       | _ => (tail, []))
    | _ => (tail, [])
  let parts := andParts main []
  let close (s : List PTok) : List PTok :=
    match s.getLast? with
    | some l => (match l.tok with | .finish _ => s | _ => s ++ [period pos])
    | none => s
  let preOf (vars : List Tok) : List PTok :=
    if !pre.isEmpty then pre else if sticky then stickyFor pres vars else []
  let withPre (vars : List Tok) (s : List PTok) : List PTok :=
    let p := preOf vars
    let s := match s with
      | t :: rest => if p.isEmpty then s else
          (match t.tok with | .word w => { t with tok := .word (Grammar.lower w) } | _ => t) :: rest
      | [] => s
    close (p ++ s)
  -- a definition inside prose, with the words before and after it
  let defSent (before after d : List PTok) : List PTok :=
    -- (the comma that continues the sentence after a display)
    let d := match d.reverse with
      | e :: c :: r =>
        if (match e.tok with | .finish _ => true | _ => false) then
          if c.tok == .msym 44 then (e :: { c with tok := .msym 46 } :: r).reverse
          else if c.tok == .msym 46 then d
          else (e :: { c with tok := .msym 46 } :: c :: r).reverse
        else d
      | _ => d
    let subject : Bool := match before.getLast? with
      | some l => isWs l [w!"is", w!"are"] && before.all (fun p => !isP p 44) &&
          (match before.head? with | some h => isW h w!"the" | none => false)
      | none => false
    let hasSig : Bool := match ((segs before).filter (·.1)).getLast? with
      | some (_, m) => m.any (fun p => p.tok == .cmd w!"to")
      | none => false
    if named && subject && hasSig then
      -- `the rank map $\zeta_c:[0,1]\to[0,1]$ is DISPLAY`
      close (preOf (headVars (d.filter fun p => match p.tok with | .ref _ _ | .begin _ | .mopen => false | _ => true)) ++
        [W pos w!"define"] ++ dropLast before ++ [W pos w!"by"] ++ d)
    else if named && subject then
      close (preOf (headVars (d.filter fun p => match p.tok with | .ref _ _ | .begin _ | .mopen => false | _ => true)) ++
        (match before with
         | t :: rest => (match t.tok with | .word w => { t with tok := .word (Grammar.lower w) } | _ => t) :: rest
         | [] => []) ++ d)
    else
    let vars := headVars (d.filter fun p => match p.tok with | .ref _ _ | .begin _ | .mopen => false | _ => true)
    let na := nameAfter after
    let nb := nameBefore before.reverse
    if named && !na.isEmpty then withPre vars ([W pos w!"we", W pos w!"write"] ++ d ++ [W pos w!"for"] ++ na)
    else if named && !nb.isEmpty then
      let p := preOf vars
      let ofVar : List PTok := match ((segs p).filter (·.1)).getLast? with
        | some (_, m) => if m.length == 3 then [W pos w!"of"] ++ m else []
        | none => []
      let cap (p : PTok) : Bool := match p.tok with | .word (c :: _) => 65 ≤ c && c ≤ 90 | _ => false
      let the : List PTok := if nb.head?.map cap == some true then [] else [W pos w!"the"]
      let ofVar := if the.isEmpty then [] else ofVar
      close (p ++ the ++ nb ++ ofVar ++ [W pos w!"is"] ++ d)
    else withPre vars (W pos w!"set" :: d)
  let rec partDefs : Nat → List PTok → List (Bool × List PTok) → List (List PTok)
    | 0, _, _ => []
    | _, _, [] => []
    | f + 1, before, (m, d) :: rest =>
      let here := if m && (hasDef d || (named && freshEq known d && !(nameBefore before.reverse).isEmpty &&
          (match d.head? with | some t => (match t.tok with | .begin _ => true | _ => false) | none => false)))
        then (if named || (rowDefs d).isEmpty then [defSent before (unsegs rest) d]
          else (rowDefs d).map fun r =>
            let vars := headVars r ++ r.filterMap fun p => match p.tok with | .mvar c => some (Tok.mvar c) | _ => none
            let p := if !pre.isEmpty then pre else if sticky then stickyFor2 pres (headVars r) vars else []
            p ++ [W pos w!"set", ⟨.mopen, pos, true⟩] ++ r ++ [⟨.mclose, pos, true⟩, period pos]) else []
      here ++ partDefs f (before ++ d) rest
  let partSents (p : List PTok) : Option (List (List PTok)) :=
    if startsDef p then
      let vars := match ((segs p).filter (·.1)).head? with | some (_, m) => headVars m | none => []
      some [withPre vars p]
    else if strict && saysMore known p then
      -- (`Then the number $y\coloneqq e$ is positive.`: the definitions, then the sentence
      -- about their letters, `Set $y\coloneqq e$. Then the number $y$ is positive.`; each
      -- defines one letter, and none stands after a word that would make the letter a
      -- variable, `… for $x\coloneqq 2$`)
      let sp := segs p
      let inlineDef (d : List PTok) : Option (List PTok) :=
        match d.head?, d.getLast? with
        | some o, some c =>
          if o.tok == .mopen && c.tok == .mclose && (d.filter isDefSign).length == 1 then
            match (d.drop 1).takeWhile (!isDefSign ·) with
            | [l] => (match l.tok with | .mvar _ | .cmd _ => some [o, l, c] | _ => none)
            | _ => none
          else none
        | _, _ => none
      let free (before : List (Bool × List PTok)) : Bool := match before.getLast? with
        | some (false, ws) => (match ws.getLast? with
          | some w => !isWs w [w!"for", w!"with", w!"at", w!"where", w!"when", w!"whenever", w!"if", w!"of",
              w!"to", w!"in", w!"on", w!"by", w!"from", w!"and", w!"or", w!"all", w!"every", w!"each",
              w!"some", w!"any", w!"as", w!"over", w!"under", w!"than"]
          | none => true)
        | some (true, _) => false
        | none => true
      let ok : Bool := (List.range sp.length).all fun i => match sp[i]? with
        | some (m, d) => !(m && hasDef d) || ((inlineDef d).isSome && free (sp.take i))
        | none => true
      let defSegs := sp.filter fun (m, d) => m && hasDef d
      if defSegs.isEmpty || !ok then none else
      let rest := unsegs (sp.map fun (m, d) => if m && hasDef d then (m, (inlineDef d).getD d) else (m, d))
      some ((defSegs.map fun (_, d) => withPre (headVars d) (W pos w!"set" :: d)) ++ [withPre [] rest])
    else
      let sp := segs p
      let ds := partDefs (sp.length + 1) [] sp
      -- (words before `, where DISPLAY` that define nothing are not read)
      if ds.isEmpty then (if whereDefs.isEmpty then none else some []) else some ds
  match parts.mapM partSents with
  | none => none
  | some pss =>
    let wd := whereDefs.flatMap fun d =>
      if named || (rowDefs d).isEmpty then [withPre (headVars d) (W pos w!"set" :: d)]
      else (rowDefs d).map fun r =>
        withPre (headVars r) ([W pos w!"set", ⟨.mopen, pos, true⟩] ++ r ++ [⟨.mclose, pos, true⟩])
    match pss.reverse with
    | last :: initR => some ((initR.reverse.flatMap id) ++ wd ++ last)
    | [] => none

/-- `…, a normalization that makes $\nu(M)=1$, $\nu(W)=-1$, and $\nu(\Pi)=0$.`: the sentence
before the comma, and the formulas as its consequences. -/
def makesSplit : List PTok → List PTok → Option (List (List PTok))
  | [], _ => none
  | t :: rest, acc =>
    let hit : Option (List PTok) :=
      match rest with
      | a :: rest' =>
        if isP t 44 && isWs a [w!"a", w!"an"] then
          let ws := rest'.takeWhile fun p => match p.tok with | .word _ => !p.math | _ => false
          match ws.reverse with
          | v :: th :: nm =>
            if isWs v [w!"makes", w!"make", w!"gives", w!"yields"] && isW th w!"that" && !nm.isEmpty && nm.length ≤ 3 then
              some (rest'.drop ws.length)
            else none
          | _ => none
        else none
      | [] => none
    match hit with
    | some after =>
      if acc.isEmpty || after.isEmpty then none
      else some [acc.reverse ++ [period t.pos], [W t.pos w!"We", W t.pos w!"have"] ++ after]
    | none => makesSplit rest (t :: acc)

/-- `… with the set $\Gamma$ of all such couplings, …`: the symbol denotes the set. -/
def setOf (known : List Codes) : List (Bool × List PTok) → Option (List (List PTok))
  | (false, w1) :: (true, m) :: (false, w2) :: rest =>
    let pos := (m.head?.map (·.pos)).getD 0
    let hit : Option (List (List PTok)) :=
      match w1.reverse, w2 with
      | k :: th :: _, o :: w2' =>
        if isW th w!"the" && isWs k [w!"set", w!"class", w!"family", w!"collection"] && isW o w!"of" &&
            (inner m).length == 1 && !((inner m).any fun p => known.contains (symKey p)) then
          let w2' := w2'.dropWhile (fun p => isWs p [w!"all", w!"such", w!"the", w!"these"])
          let nm := w2'.takeWhile fun p => match p.tok with | .word _ => !p.math | _ => false
          if nm.isEmpty then none
          else some [[W pos w!"Let"] ++ m ++ [W pos w!"denote", th, k, o] ++ nm ++ [period pos]]
        else none
      | _, _ => none
    match hit with
    | some r => some r
    | none => setOf known ((true, m) :: (false, w2) :: rest)
  | _ :: rest => setOf known rest
  | [] => none

/-- `\mathbb{E}[…]` as `\mathbb{E}_\gamma[…]`. -/
def expUnder (g : PTok) : List PTok → List PTok
  | a :: b :: c :: d :: e :: rest =>
    if a.tok == .cmd w!"mathbb" && b.tok == .lbrace && c.tok == .mvar 69 && d.tok == .rbrace && e.tok == .msym 91 then
      a :: b :: c :: d :: { e with tok := .msym 95 } :: g :: e :: expUnder g rest
    else a :: expUnder g (b :: c :: d :: e :: rest)
  | ts => ts

/-- `If $(X,Z)$ follows the coupling associated with $C\in\mathcal{C}$, then …
\mathbb{E}[XZ] …`: the expectations are those under that coupling. -/
def followsCoupling (toks : List PTok) : Option (List (List PTok)) :=
  match segs toks with
  | (false, [i]) :: (true, _) :: (false, ws) :: (true, m) :: (false, th) :: rest =>
    let pos := i.pos
    let g : PTok := ⟨.cmd w!"gamma", pos, true⟩
    match th with
    | c :: t :: th' =>
      if isW i w!"if" && wordsOf ws == [w!"follows", w!"the", w!"coupling", w!"associated", w!"with"] &&
          isP c 44 && isW t w!"then" && !toks.any (fun p => p.tok == .cmd w!"gamma") &&
          (inner m).any (fun p => p.tok == .cmd w!"in") then
        let v := (inner m).take 1
        some [[W pos w!"Let"] ++ m ++ [comma pos, W pos w!"and", W pos w!"let", ⟨.mopen, pos, true⟩, g, ⟨.mclose, pos, true⟩,
            W pos w!"be", W pos w!"the", W pos w!"coupling", W pos w!"associated", W pos w!"with",
            ⟨.mopen, pos, true⟩] ++ v ++ [⟨.mclose, pos, true⟩, period pos],
          [W pos w!"Then"] ++ expUnder g (th' ++ unsegs rest)]
      else none
    | _ => none
  | _ => none

/-- `[Consequently,] $\rho$, $\nu$, and $\eta$ depend affinely on the copula.`: each of them
is affine. -/
def dependAffinely (toks : List PTok) : Option (List (List PTok)) :=
  let body := match toks.getLast? with
    | some l => if isP l 46 then dropLast toks else toks
    | none => toks
  let body := match body with
    | a :: c :: r => if (match a.tok with | .word _ => true | _ => false) && isP c 44 then r else body
    | _ => body
  let ss := segs body
  match ss.reverse with
  | (false, ws) :: before =>
    let w := wordsOf ws
    if (w.take 4 == [w!"depend", w!"affinely", w!"on", w!"the"] || w.take 4 == [w!"depends", w!"affinely", w!"on", w!"the"]) && w.length ≤ 6 then
      let ok := before.all fun (m, ts) => if m then (inner ts).length == 1 else (wordsOf ts).all fun x => x == [44] || x == w!"and"
      let ms := (before.reverse.filter (·.1)).map (·.2)
      if ok && !ms.isEmpty then
        some (ms.map fun m => m ++ [W 0 w!"is", W 0 w!"affine", period 0])
      else none
    else none
  | _ => none

/-- Replace the tokens `old` by `new` in a formula. -/
def substToks (old new : List Tok) : Nat → List PTok → List PTok
  | 0, ts => ts
  | _, [] => []
  | f + 1, t :: rest =>
    if !old.isEmpty && ((t :: rest).take old.length).map (·.tok) == old then
      new.map (fun k => { t with tok := k }) ++ substToks old new f ((t :: rest).drop old.length)
    else t :: substToks old new f rest

/-- `[In particular,] if some $\gamma^*\in\Gamma$ satisfies $\gamma^*(K)=1$, then the
maximizers of $\gamma\mapsto e$ over $\Gamma$ are exactly the couplings concentrated on $K$.`:
if there is such an object, then `e` is the supremum exactly for the `\gamma` with
`\gamma(K)=1`. -/
def maximizers (toks : List PTok) : Option (List (List PTok)) :=
  let pos := (toks.head?.map (·.pos)).getD 0
  let body := match toks.getLast? with
    | some l => if isP l 46 then dropLast toks else toks
    | none => toks
  let ss := segs body
  let ss := match ss with
    | (false, w) :: rest =>
      (match wordsOf w with
       | [a, b, c, d, e] => if a == w!"in" && b == w!"particular" && c == [44] && d == w!"if" && e == w!"some" then some rest else none
       | [d, e] => if d == w!"if" && e == w!"some" then some rest else none
       | _ => none)
    | _ => none
  match ss with
  | some [(true, m), (false, w1), (true, p), (false, w2), (true, f), (false, w3), (true, a), (false, w4), (true, k)] =>
    let ws2 := wordsOf w2
    let ws4 := wordsOf w4
    let isMaxW := ws2 == [[44], w!"then", w!"the", w!"maximizers", w!"of"]
    let isMinW := ws2 == [[44], w!"then", w!"the", w!"minimizers", w!"of"]
    if wordsOf w1 == [w!"satisfies"] && (isMaxW || isMinW) && wordsOf w3 == [w!"over"] &&
        ws4.take 3 == [w!"are", w!"exactly", w!"the"] && ws4.drop (ws4.length - 2) == [w!"concentrated", w!"on"] then
      let mi := inner m
      let var0 := (mi.takeWhile (fun t => t.tok != .cmd w!"in")).map (·.tok)
      let dom0 := mi.drop (var0.length + 1)
      let fi := inner f
      match fi with
      | v :: arrow :: e =>
        let used (n : Codes) : Bool := body.any fun t => t.tok == .cmd n
        let fresh := [w!"mu", w!"sigma", w!"tau", w!"theta", w!"chi"].filter (!used ·)
        if arrow.tok == .cmd w!"mapsto" && !var0.isEmpty && !dom0.isEmpty && fresh.length ≥ 2 then
          let f1 : Tok := .cmd (fresh.getD 0 [])
          let f2 : Tok := .cmd (fresh.getD 1 [])
          let mt (k : Tok) : PTok := ⟨k, pos, true⟩
          let M (ts : List PTok) : List PTok := [mt .mopen] ++ ts ++ [mt .mclose]
          let ai := inner a
          let sup : Tok := .cmd (if isMaxW then w!"sup" else w!"inf")
          some [[W pos w!"For", W pos w!"every"] ++ M ([v, mt (.cmd w!"in")] ++ ai) ++
            [comma pos, W pos w!"if", W pos w!"there", W pos w!"is"] ++ M ([mt f1, mt (.cmd w!"in")] ++ dom0) ++
            [W pos w!"such", W pos w!"that"] ++ M (substToks var0 [f1] (p.length + 1) (inner p)) ++
            [comma pos, W pos w!"then"] ++
            M (e ++ [mt (.msym 61), mt sup, mt (.msym 95), mt .lbrace, mt f2, mt (.cmd w!"in")] ++ ai ++ [mt .rbrace] ++
              substToks [v.tok] [f2] (e.length + 1) e) ++
            [W pos w!"if", W pos w!"and", W pos w!"only", W pos w!"if"] ++
            M ([v, mt (.msym 40)] ++ inner k ++ [mt (.msym 41), mt (.msym 61), mt (.mnum 1)]) ++ [period pos]]
        else none
      | _ => none
    else none
  | _ => none

/-! ### Definitions inside the statement of a result

`Let $m$ denote $\frac{a+b}2$.`, `Let $x$ denote a real number.`, `Setting $y\coloneqq x^2$,
we have …`, `…, which we call the \emph{lift} of $x$, …`: in the statement of a result (not
of a definition), each as the sentence of a form that is read. -/

/-- A sentence of the statement of a result that is not a definition. -/
def inStatement (s : Sentence) : Bool := match s.ctx.kind with
  | .result e => e.take 3 != w!"def"
  | _ => false

/-- `let $X$ denote $e$` as `let $X\coloneqq e$`; `let $X$ denote a NP` as `let $X$ be a NP`;
`let $X$ denote the WORDS $e$ [of …]` (up to four words: `the number`, `the arithmetic mean`)
as `let $X\coloneqq e$`: the words name the value and are not read. -/
def letDenote : Nat → List PTok → List PTok
  | 0, ts => ts
  | _, [] => []
  | f + 1, t :: rest =>
    let mo : PTok := ⟨.mopen, t.pos, true⟩
    let mc : PTok := ⟨.mclose, t.pos, true⟩
    let defeq : PTok := ⟨.cmd w!"coloneqq", t.pos, true⟩
    let hit : Option (List PTok × List PTok) := do
      if !isW t w!"let" then none
      let (x, r1) ← mathAt rest
      if x.any (fun p => p.tok == .cmd w!"coloneqq") then none
      let d ← r1.head?
      if !isW d w!"denote" then none
      let r2 := r1.drop 1
      let lhs := [t, mo] ++ x ++ [defeq]
      match mathAt r2 with
      | some (e, r3) => some (lhs ++ e ++ [mc], r3)
      | none =>
        let a ← r2.head?
        if isWs a [w!"a", w!"an"] then some ([t, mo] ++ x ++ [mc, { d with tok := .word w!"be" }], r2)
        else if isW a w!"the" then
          let ws := (r2.drop 1).takeWhile fun p => match p.tok with | .word _ => !p.math | _ => false
          -- (a noun in apposition: no preposition, and no word that selects among values,
          -- `the set of subgroups of $G$`, `the least element $k$`)
          if ws.isEmpty || ws.length > 4 || ws.any (fun p => isWs p apposStops) then none
          let (e, r3) ← mathAt ((r2.drop 1).drop ws.length)
          -- (`of $a$ and $b$`: what the words name it of; formulas and `and` only)
          let r4 ← match r3 with
            | o :: more =>
              if isW o w!"of" then
                let tail := more.takeWhile (fun p => !(isP p 44 || isP p 46 || isP p 59))
                let ok := !tail.isEmpty && (segs tail).all fun (m, ts) => m || ts.all (isW · w!"and")
                if ok then some (more.drop tail.length) else none
              else some r3
            | [] => some r3
          some (lhs ++ e ++ [mc], r4)
        else none
    match hit with
    | some (out, r) => out ++ letDenote f r
    | none => t :: letDenote f rest

/-- `Setting $y\coloneqq e$, we have …` (`Putting`, `Defining`): the definition, then the
rest of the sentence. -/
def settingSplit (toks : List PTok) : Option (List (List PTok)) := do
  let t ← toks.head?
  if !isWs t [w!"setting", w!"putting", w!"defining"] then none
  let (x, r1) ← mathAt (toks.drop 1)
  if !hasDef x then none
  let c ← r1.head?
  if !isP c 44 || (r1.drop 1).isEmpty then none
  some [[W t.pos w!"Set", ⟨.mopen, t.pos, true⟩] ++ x ++ [⟨.mclose, t.pos, true⟩, period t.pos], r1.drop 1]

/-- The words that begin a name that an object is given (`, which we call`, `, that we refer
to as`). -/
def namingWords : List (List Codes) :=
  [[w!"which", w!"we", w!"call"], [w!"that", w!"we", w!"call"], [w!"which", w!"we", w!"will", w!"call"],
   [w!"which", w!"we", w!"shall", w!"call"], [w!"which", w!"we", w!"refer", w!"to", w!"as"],
   [w!"that", w!"we", w!"refer", w!"to", w!"as"], [w!"which", w!"we", w!"will", w!"refer", w!"to", w!"as"],
   [w!"which", w!"we", w!"shall", w!"refer", w!"to", w!"as"], [w!"which", w!"is", w!"called"],
   [w!"which", w!"will", w!"be", w!"called"], [w!"called"]]

/-- A name: a few words and formulas, with none of `notInName` and no display. -/
def isName (name : List PTok) : Bool :=
  !name.isEmpty && name.length ≤ 12 &&
    name.any (fun p => match p.tok with | .word _ => !p.math | _ => false) &&
    !name.any (fun p => isWs p notInName || (match p.tok with | .begin _ | .finish _ => true | _ => false))

/-- `…, which we call the \emph{lift} of $x$, …`, `… (which we call the \emph{peak})`,
`…, that we refer to as the \emph{bound}.`: the sentence without the clause. The name is not
read: it names the object and says nothing about it. -/
def dropNamed : Nat → List PTok → Option (List PTok)
  | 0, _ => none
  | _, [] => none
  | f + 1, c :: rest =>
    let hit : Option (List PTok) := do
      if !(isP c 44 || isP c 40) then none
      let r ← namingWords.findSome? (afterWords · rest)
      let name := r.takeWhile fun p => !(isP p 44 || isP p 46 || isP p 59 || isP p 41 || isP p 58)
      if !isName name then none
      let after := r.drop name.length
      match after with
      | e :: more =>
        if isP c 40 then (if isP e 41 then some more else none)
        else if isP e 44 then some more
        else if isP e 46 then some after
        else none
      | [] => if isP c 40 then none else some []
    match hit with
    | some r => some ((dropNamed f r).getD r)
    | none => (dropNamed f rest).map (c :: ·)

/-- `We call $y$ the \emph{lift} of $x$.`, `We refer to $y$ as the \emph{lift} of $x$.`: a
name for an object, which says nothing about it (no sentence). -/
def namingSentence (toks : List PTok) : Option (List (List PTok)) := do
  let body := match toks.getLast? with
    | some l => if isP l 46 then dropLast toks else toks
    | none => toks
  let viaCall : Option (List PTok) := do
    let r ← afterWords [w!"we", w!"call"] body
    let (_, r1) ← mathAt r
    let a ← r1.head?
    if isWs a [w!"the", w!"a", w!"an"] then some r1 else none
  let viaRefer : Option (List PTok) := do
    let r ← afterWords [w!"we", w!"refer", w!"to"] body <|> afterWords [w!"we", w!"will", w!"refer", w!"to"] body <|>
      afterWords [w!"we", w!"shall", w!"refer", w!"to"] body
    let (_, r1) ← mathAt r
    afterWords [w!"as"] r1
  let name ← viaCall <|> viaRefer
  if isName name then some [] else none

/-- `…; we refer to $y$ as the \emph{balance} of $x$.`: the sentence before the semicolon. -/
def namedAfterSemicolon (toks : List PTok) : Option (List PTok) :=
  let i := toks.findIdx (isP · 59)
  match toks[i]?, namingSentence (toks.drop (i + 1)) with
  | some c, some _ => some (toks.take i ++ [period c.pos])
  | _, _ => none

/-- A single object and one named attribute. The expanded sentences must
all elaborate together. Only the coordinated form with one explicit owner
licenses "its". The ordinary notion lookup checks the type of the owner. -/
def namedAttribute (ts : List PTok) : Option (List (List PTok)) := do
  let first ← ts.head?
  let dot ← ts.getLast?
  guard (isW first w!"let" && isP dot 46)
  let pos := first.pos
  let ([owner], after) ← mathAt (ts.drop 1) | none
  guard (!(symKey owner).isEmpty)
  let r ← afterWords [w!"be"] after
  let art ← r.head?
  guard (isWs art [w!"a", w!"an"])
  let plain (p : PTok) : Bool := match p.tok with
    | .word _ => !isWs p [w!"of", w!"with", w!"and", w!"or", w!"if", w!"unless", w!"where"]
    | _ => false
  let noun := r.takeWhile plain
  guard (noun.length > 1)
  let sep :: rest ← pure (r.drop noun.length) | none
  let obj := (ts.take (ts.length - r.length)) ++ noun ++ [dot]
  let formula (xs : List PTok) : List PTok := [⟨.mopen, pos, true⟩] ++ xs ++ [⟨.mclose, pos, true⟩]
  let intro (x : PTok) (attr : List PTok) : List PTok :=
    [first] ++ formula [x] ++ [W pos w!"be", W pos w!"the"] ++ attr ++
      [W pos w!"of"] ++ formula [owner] ++ [dot]
  if isP sep 44 then
    let r ← afterWords [w!"and", w!"let"] rest
    let ([x], r) ← mathAt r | none
    let attr ← afterWords [w!"be", w!"its"] r
    let attr := dropLast attr
    guard (!(symKey x).isEmpty && owner.tok != x.tok && !attr.isEmpty && attr.all plain)
    return [obj, intro x attr]
  guard (isWs sep [w!"of", w!"with"])
  let attr := rest.takeWhile plain
  guard (!attr.isEmpty)
  let (x :: more, [_]) ← mathAt (rest.drop attr.length) | none
  guard (!(symKey x).isEmpty && owner.tok != x.tok)
  if more.isEmpty then return [obj, intro x attr]
  let rel ← more.head?
  guard (more.length > 1 && (match rel.tok with
    | .msym 60 | .msym 62 => true
    | .cmd n => [w!"ge", w!"geq", w!"le", w!"leq"].contains n
    | _ => false))
  return [obj, intro x attr, [W pos w!"Suppose", W pos w!"that"] ++ formula (x :: more) ++ [dot]]

/-- The readings of a sentence of a statement with a definition or a name inside it. -/
def statementDefs (toks : List PTok) : List (List (List PTok)) :=
  let n := toks.length + 1
  let toks0 := (namedAfterSemicolon toks).getD toks
  let named := (dropNamed n toks0).getD toks0
  let denoted := letDenote n named
  (if denoted != toks then [[denoted]] else []) ++ ([namedAttribute toks, settingSplit denoted, namingSentence toks].filterMap id)

/-- A fallback may split a definition, but cannot lose a restriction. Check
positions too: a repeated symbol elsewhere cannot stand in for the missing one.
A formula embedded in narrative can have an explanatory continuation (as
in "the maps ... describe ..."). This never licenses a free-standing
assignment to discard its complement. -/
def coversDefinition (known : List Codes) (s : Sentence) (parts : List Sentence) : Bool :=
  let src := s.toks
  let groups := segs src
  let isDef (g : Bool × List PTok) := g.1 && (hasDef g.2 || freshEq known g.2)
  if !src.any isDefSign && !(src.any (fun p =>
      isWs p [w!"if", w!"when", w!"whenever", w!"unless", w!"where", w!"except", w!"provided", w!"for", w!"on"]) && groups.any isDef) then true else
  if inStatement s && (statementDefs src).contains (parts.map (·.toks)) then true else
  let kept := parts.flatMap (·.toks)
  let retained (p : PTok) := kept.any fun q => p.pos == q.pos && (p.tok == q.tok ||
    match p.tok, q.tok with
    | .word u, .word v => Grammar.lower u == Grammar.lower v
    | _, _ => false)
  let covered (p : PTok) := match p.tok with
    | .mopen | .mclose | .begin _ | .finish _ | .ref .label _ => true
    | .msym 44 | .msym 46 => true
    | .punct c => [44, 46, 58, 59].contains c || retained p
    | .word _ => isWs p [w!"we", w!"also", w!"now", w!"then", w!"set", w!"put",
        w!"define", w!"write", w!"let", w!"and", w!"the", w!"a", w!"an",
        w!"setting", w!"putting", w!"defining"] || retained p
    | _ => retained p
  if src.all covered then true else
  if s.ctx.kind != .text || !groups.any isDef then false else
  let before := (groups.takeWhile (!isDef ·)).flatMap (·.2)
  let after := ((groups.reverse.takeWhile (!isDef ·)).reverse.flatMap (·.2)).dropWhile (isP · 44)
  let naming := after.head?.any fun p => isWs p [w!"denotes", w!"denote"]
  let cited := after.head?.any (isW · w!"see") && after.any (fun p => match p.tok with | .ref .cite _ => true | _ => false)
  let narrative := cited || before.any (fun p => isWs p [w!"a", w!"an", w!"the"]) || naming
  let explanation := cited || after.all covered || after.head?.any fun p =>
    isWs p [w!"as", w!"which", w!"is", w!"are", w!"describe", w!"describes", w!"denotes", w!"denote"]
  let restriction (p : PTok) := isWs p [w!"unless", w!"when", w!"whenever", w!"except",
    w!"provided", w!"assuming", w!"suppose", w!"otherwise", w!"only", w!"subject",
    w!"restricted", w!"outside", w!"under", w!"whilst", w!"while", w!"given"] ||
    (isW p w!"if" && !(naming && (before.reverse.take 1).contains p && before.all (fun q => !q.math)))
  let droppedBound := before.any fun p => !retained p && (match p.tok with
    | .msym 60 | .msym 62 | .msym 61 => true
    | .cmd n => [w!"le", w!"ge", w!"leq", w!"geq", w!"neq"].contains n
    | _ => false)
  narrative && explanation && !droppedBound &&
    !(src.any fun p => restriction p && !retained p && !(isW p w!"given" && (afterWords [w!"as", w!"given"] after).isSome)) &&
    !(after.any fun p => !cited && isWs p [w!"for", w!"on", w!"where", w!"with", w!"at"] && !retained p) &&
    (groups.filter isDef).all (fun g => g.2.all covered)

/-- The readings of an unread sentence to try, in order, each with the object it says a
value is attained by (for `its` in the next sentence). -/
def variants (known : List Codes) (ops : List (List Codes × Codes)) (pres : List (List PTok))
    (it : List PTok) (s : Sentence) : List (List Sentence × List PTok) :=
  let mk (v : List (List PTok)) : List Sentence := v.map fun ts => { s with toks := ts }
  -- Preserve the entire complement of the verb, even when it fails to parse.
  let also := match s.toks with
    | w :: a :: v :: more =>
      if isW w w!"we" && isW a w!"also" && isWs v [w!"set", w!"put", w!"define", w!"write"]
      then [(mk [w :: v :: more], [])] else []
    | _ => []
  let vs := [(false, true), (true, true), (false, false), (true, false)].filterMap fun (st, nm) =>
    expand known pres st nm s.toks (s.ctx.kind != .text)
  -- (a definition or a name inside the statement of a result)
  also ++ (if inStatement s then (statementDefs s.toks).map fun v => (mk v, []) else []) ++
  (match attained known ops it s.toks with
   | some (v, x) => [(mk v, x)]
   | none => []) ++
  ([makesSplit s.toks [], setOf known (segs s.toks), followsCoupling s.toks, dependAffinely s.toks,
      maximizers s.toks].filterMap
    fun o => o.map fun v => (mk v, [])) ++
  ((vs.eraseDups.filter (· != [s.toks])).map fun v => (mk v, [])) ++
  -- a statement about a letter that a definition introduced (`For $c\in[0,1]$, …`): about
  -- every such value
  (let base := tidyRef (tidy s.toks)
   let letters : List Tok := (base.filterMap fun p => match p.tok with
     | .mvar c => if p.math then some (Tok.mvar c) else none
     | _ => none).eraseDups
   let lower (ts : List PTok) : List PTok := match ts with
     | t :: rest => (match t.tok with | .word w => { t with tok := .word (Grammar.lower w) } | _ => t) :: rest
     | [] => []
   let withPre : List (List PTok) :=
     if (match s.ctx.kind with | .proof => true | _ => false) || (forPrefix base).isSome then [] else
     ((letters.map fun l => stickyFor pres [l]).filter (!·.isEmpty)).eraseDups.map fun pre => pre ++ lower base
   ((if base != s.toks then [base] else []) ++ withPre.take 3).map fun v => (mk [v], []))

end Flex

open Compile in
/-- Compile one sentence. A failing sentence leaves no trace in the state. -/
def compileOneWith (useFixed : Bool) (envs : List (Codes × Nat)) (c : CState) (s : Sentence) : CState :=
  -- entering a new environment resets proof-local state
  let st0 := c.st
  let proved : Option Nat := match s.ctx.kind with
    | .proof => envs.lookup s.ctx.proves
    | _ => none
  -- a proof starts with the variables of the result it proves
  let inheritedBinders : List BindInfo := match proved with
    | some e => (st0.resultBinders.lookup e).getD []
    | none => []
  -- (the sequences of the result a proof proves, and those fixed in the text, stay)
  let seqs0 := st0.seqs.filter fun e => inheritedBinders.any (·.name == e.1) || st0.fixed.any (·.2.name == e.1)
  -- (and with its hypotheses, other than those of its cases and those it refuted)
  let inheritedHyps : List Hyp := match proved with
    | some e => ((st0.resultHyps.lookup e).getD []).filter fun h => h.item == 0
    | none => []
  let st0 := if st0.proofEnv != s.ctx.env then
      { st0 with proofEnv := s.ctx.env, proofCites := [], proofSteps := [], topic := Topic.none, envBinders := inheritedBinders, seqs := seqs0,
                 envHyps := inheritedHyps, hypUsed := false }
    else st0
  -- the letters that the running text has bound and that hold here (`Let $G$ be a group.`
  -- before the result, in its section; `Throughout, $K$ denotes a field.`), where the
  -- sentence uses one that the result has not bound: variables of the result, before its
  -- own, with the types they are about
  let st0 := { st0 with pendingFinding := none }
  let st0 := if !useFixed || s.ctx.kind == .text then st0 else
    let inForce := (st0.fixedAt s.ctx.sec).reverse.filter fun b => !st0.envBinders.any (·.name == b.name)
    if inForce.isEmpty then st0 else
    -- (with the displays that the sentence states again by their reference)
    let toksX := Notation.expandRefs (Notation.labelledDisplays (s.toks.length + 1) s.toks [] ++ st0.displays) (s.toks.length + 1) s.toks
    let ids : List Codes := match Grammar.chunks (toksX.length + 1) toksX [] with
      | some cs => (cs.flatMap fun (ch : Chunk) => match ch with
        | .m ts => (match Math.parseFormula ts with
          | some m => freeIds 64 [] m ++ subKeys 64 m ++ symUses st0 m
          -- (a formula without a reading: its letters)
          | none => ts.filterMap fun (t : MTok) => match t with | .id n => some n | .cmd n => some (92 :: n) | _ => none)
        | _ => []).eraseDups
      | none => []
    -- (a letter that the sentence binds itself, after `for every`, `there is`, `let`: not the
    -- one of the text. `For every abelian group $G$, …`, `There is a real number $b$ with …`)
    let quant : List Codes := [w!"all", w!"every", w!"each", w!"any", w!"some", w!"is", w!"are", w!"exists", w!"exist",
      w!"let", w!"fix", w!"choose", w!"pick", w!"take", w!"given", w!"no"]
    let varsOf (ts : List MTok) : List Codes := match Grammar.binderMath ts with
      | some (vs, _) => vs
      | none => match Math.parseFormula ts with
        | some (.id n) => [n]
        | some (.conj xs) | some (.tuple xs) => xs.filterMap fun (x : MT) => match x with | .id n => some n | _ => none
        | _ => []
    let rec boundHere : Nat → List Chunk → Bool → List Codes
      | 0, _, _ => []
      | _ + 1, [], _ => []
      | f + 1, .w w :: rest, q => boundHere f rest (q || quant.contains (Grammar.lower w))
      | f + 1, .m ts :: rest, q => (if q then varsOf ts else []) ++ boundHere f rest false
      | f + 1, _ :: rest, _ => boundHere f rest false
    let own : List Codes := match Grammar.chunks (toksX.length + 1) toksX [] with
      | some cs => boundHere (cs.length + 1) cs false
      | none => []
    let ids := ids.filter fun n => !own.contains n
    let used := usedBinders inForce (ids.filter fun n => inForce.any (·.name == n)) (fun _ => true) (standing := true)
    -- (the types first, in the order in which the article bound them: a vector space after
    -- the field of its scalars; then the objects, none of which is about another)
    let kindOf (b : BindInfo) : Option Nat := match b.ty with | .kind k => some k | _ => none
    let kinds := (used.filter fun b => (kindOf b).isSome).foldl (fun (acc : List BindInfo) b =>
      acc.takeWhile (fun a => (kindOf a).getD 0 ≤ (kindOf b).getD 0) ++ [b] ++
        acc.dropWhile (fun a => (kindOf a).getD 0 ≤ (kindOf b).getD 0)) []
    let used := kinds ++ used.filter fun b => (kindOf b).isNone
    if (ids.filter fun n => inForce.any (·.name == n)).isEmpty then st0 else
    -- (a variable of the text that is about a type which an earlier sentence of the result
    -- has taken from the text already, `Let $x\in X$. Suppose that $f(x)=x$.` after `Let
    -- $f\colon X\to X$ be a map` in the text: it comes after that type, so after the
    -- variables of the result so far. One whose condition names another variable of the
    -- text by its place cannot be put there: a finding)
    let kindsIn (bs : List BindInfo) : List Nat := bs.filterMap kindOf
    let about (b : BindInfo) : List Nat := b.ty.tvars ++ ((b.pred.map tvarsIn).getD [])
    let late : List BindInfo := used.foldl (fun (acc : List BindInfo) b =>
      if (about b).any fun k => (kindsIn st0.envBinders).contains k || ((kindsIn acc).contains k && kindOf b != some k)
      then acc ++ [b] else acc) []
    let early := used.filter fun b => !late.contains b
    if late.any (fun b => b.pred.any fun q => shift 1 0 q != q) then
      { st0 with pendingFinding := some (w!"this sentence uses $" ++ (((late.filter fun b => (kindOf b).isNone).map (·.name)).intersperse w!"$, $").flatten ++
          w!"$ of the running text, which is about a type and a set that an earlier sentence of the result has taken from the text: say in the first sentence of the result what it is (Let … be …)") }
    else { st0 with envBinders := early ++ st0.envBinders ++ late }
  -- the hypothesis of a case ends with its item
  let st0 := { st0 with envHyps := st0.envHyps.filter fun h => h.item == 0 || s.ctx.items.contains h.item }
  -- definitions local to a result are visible in it and in its proof
  -- (in the running text, a value named by its function's letter is for its sentence)
  let st0 := { st0 with curEnv := s.ctx.env, curProved := proved, abbrevs := st0.abbrevs.filter (·.1 != 0) }
  -- (the environment of each proof, for `… from the proof of Theorem~\ref{l}`)
  let st0 := if s.ctx.kind == .proof && !st0.proofEnvs.any (·.2 == s.ctx.env) then
      { st0 with proofEnvs := (s.ctx.proves, s.ctx.env) :: st0.proofEnvs } else st0
  let st0 := match s.ctx.kind with
    | .result _ => if !s.ctx.label.isEmpty && !st0.resultEnvs.any (·.2 == s.ctx.env) then
        { st0 with resultEnvs := (s.ctx.label, s.ctx.env) :: st0.resultEnvs } else st0
    | _ => st0
  let st0 := { st0 with varDoms := st0.varDoms.filter (·.1 != 0) }
  let ps := match s.ctx.kind with
    | .proof => if c.proofs.any (·.env == s.ctx.env) then c.proofs
      else c.proofs ++ [({ env := s.ctx.env, proves := s.ctx.proves, steps := [], cites := [], complete := true } : ProofInfo)]
    | _ => c.proofs
  let incomplete (ps : List ProofInfo) : List ProofInfo :=
    ps.map fun p => if p.env == s.ctx.env then { p with complete := false } else p
  -- `satisfying \eqref{l}`, with `l` a display of the same sentence: that display
  -- `Under the hypotheses of Theorem~\ref{t}, …` (`assumptions`, `conditions`; `In the setting
  -- of Lemma~\ref{t}, …`), at the start of a result: the variables of `t`, with its hypotheses,
  -- are those of this result, as after `Let $x$ and $y$ be as in Theorem~\ref{t}.`
  let underOf : Option (Codes × List PTok) :=
    if !(match s.ctx.kind with | .result _ => true | _ => false) || !st0.envBinders.isEmpty then none else
    let lead := s.toks.takeWhile fun p => !p.math && (match p.tok with | .word _ => true | _ => false)
    let ws := lead.filterMap fun p => match p.tok with | .word w => some (Grammar.lower w) | _ => none
    let allowed : List Codes := [w!"under", w!"with", w!"in", w!"the", w!"same", w!"hypotheses", w!"assumptions", w!"conditions",
      w!"setting", w!"setup", w!"and", w!"notation", w!"of", w!"as", w!"theorem", w!"lemma", w!"proposition", w!"corollary"]
    if ws.isEmpty || ws.length > 12 || !ws.all allowed.contains ||
        !(ws.head?.any fun w => [w!"under", w!"with", w!"in"].contains w) ||
        !(ws.any fun w => [w!"hypotheses", w!"assumptions", w!"conditions", w!"setting", w!"setup"].contains w) ||
        !(ws.getLast?.any fun w => [w!"theorem", w!"lemma", w!"proposition", w!"corollary"].contains w) then none else
    match s.toks.drop lead.length with
    | r :: rest => (match r.tok with
      | .ref .ref l =>
        let rest := match rest with
          | c :: r' => if c.tok == .punct 44 then r' else rest
          | [] => rest
        if rest.isEmpty then none else some (l, rest)
      | _ => none)
    | [] => none
  let (st0, s) : St × Sentence := match underOf with
    | some (l, rest) =>
      match st0.resultEnvs.lookup l with
      | some e =>
        let bs := (st0.resultBinders.lookup e).getD []
        let hyps : List Hyp := ((st0.resultHyps.lookup e).getD []).filter fun (h : Hyp) => h.item == 0 && !h.contra
        if bs.isEmpty && hyps.isEmpty then (st0, s)
        else ({ st0 with envBinders := bs, envHyps := st0.envHyps ++ hyps }, { s with toks := rest })
      | none => (st0, s)
    | none => (st0, s)
  -- (also a display of an earlier sentence: `Suppose that \eqref{l} holds.`)
  let here := Notation.labelledDisplays (s.toks.length + 1) s.toks []
  let expanded := Notation.expandRefs (here ++ st0.displays) (s.toks.length + 1) s.toks
  let st0 := if here.isEmpty then st0 else { st0 with displays := here ++ st0.displays.filter fun (l, _) => !here.any (·.1 == l) }
  let s := { s with toks := Notation.statementWordings (Notation.formulaWordings (expanded.length + 1) true false expanded) }
  -- the article's notations, in the formulas of later sentences
  -- (a symbol that a result or its proof defines, `h_t`, hides a notation of the article
  -- written with the same letter, `h_C`: in the sentence that defines it and after it)
  let target := (envs.lookup s.ctx.proves).getD 0
  let hidden : List Nat :=
    (Notation.mathSegs s.toks [] false []).filterMap Notation.definedLetter ++
    ((st0.globs.zip (List.range st0.globs.length)).filterMap fun (g, i) =>
      match g.key, st0.locals.lookup i with
      | ch :: rest, some e =>
        if (rest.isEmpty || rest.head? == some 95) && (e == s.ctx.env || (s.ctx.kind == .proof && e == target))
        then some ch else none
      | _, _ => none)
  -- (a notation that a result or a proof declares is one of that result and its proof)
  let templates := st0.templates.filter fun t =>
    (t.env.all fun e => e == s.ctx.env || (s.ctx.kind == .proof && e == target)) && match t.pat with
    | .fixed (.mvar ch) :: _ => !hidden.contains ch
    | _ => true
  let toks0 := s.toks
  let s := if templates.isEmpty || Notation.declares s.toks then s
    else { s with toks := Notation.rewriteAll templates s.toks }
  -- `On the event $φ$, we have $ψ$`: one formula about every value of the sample
  let s := { s with toks := Notation.onEvent (s.toks.length + 1) s.toks }
  -- a notation that binds a variable of its argument is not applied: a finding
  let capturedVar := Notation.captured s.toks
  let conflict := !templates.isEmpty && s.toks.any (·.tok == Notation.conflictMark)
  let s := if capturedVar.isSome || conflict then { s with toks := toks0 } else s
  -- other wordings of the forms that are read, then the words of the article's conventions
  let asWritten := s.toks
  let stdToks := Notation.rewriteWords Notation.standardWords (s.toks.length + 1) none s.toks
  let stdToks := Notation.familyVars stdToks
  let stdToks := Notation.andOver (stdToks.length + 1) stdToks
  let withs : List (List Codes) := st0.vocab.generic.kindMods.filterMap fun (m : Modifier) =>
    match m.phrase with
    | .w w :: rest => if w == w!"with" && m.ty == .kind 0 && rest.all (fun i => match i with | .w _ => true | _ => false)
        then some (rest.filterMap fun i => match i with | .w x => some x | _ => none) else none
    | _ => none
  let stdToks := Notation.hasWith withs (stdToks.length + 1) stdToks
  let stdToks := Notation.seqRanges (stdToks.length + 1) stdToks
  let stdToks := Notation.satisfiesForm (stdToks.length + 1) stdToks
  -- (`is called NAME whenever COND`: the condition of a definition, not a range)
  let stdToks :=
    let lw (p : PTok) : Option Codes := if p.math then none else match p.tok with | .word w => some (Grammar.lower w) | _ => none
    if stdToks.any (fun p => [some w!"call", some w!"called", some w!"say", some w!"said"].contains (lw p)) then
      stdToks.map fun p => if lw p == some w!"whenever" then { p with tok := .word w!"if" } else p
    else stdToks
  let finish (ts : List PTok) : List PTok :=
    let ts := Notation.standardForms (ts.length + 1) false false none ts
    -- (`a (possibly infinite) group`: a group; `a compact, connected metric space`: a compact
    -- connected metric space)
    let ts := Notation.dropUnconstraining (ts.length + 1) ts
    let ts := Notation.dropCounts ts
    let ts := Notation.oneToOne (ts.length + 1) ts
    -- (`{n\choose k}`, `\stackrel{(a)}{\le}`)
    let ts := Notation.annotatedRel (ts.length + 1) (Notation.chooseBinom (ts.length + 1) ts)
    let ts := Notation.unbraceFont (ts.length + 1) ts
    let ts := Notation.adjectiveCommas st0.vocab (st0.notions.map (·.1)) ts
    if st0.wordAliases.isEmpty then ts else Notation.rewriteWords st0.wordAliases (ts.length + 1) none ts
  let s := { s with toks := finish stdToks }
  -- the symbols this sentence introduces, if it is not read
  let unread : List Codes := introducedSymbols s.toks
  -- (of prose, symbols of the article; of a result or a proof, of that result only)
  let st0u := if s.ctx.kind == .text then { st0 with unreadIds := (st0.unreadIds ++ unread.filter (!st0.unreadIds.contains ·)) }
    else { st0 with unreadLocal := st0.unreadLocal ++ unread.map (s.ctx.env, ·) }
  -- a symbol for a quantity that the article does not define (`Let $\chi(G)$ denote the
  -- chromatic number of a graph $G$.`), if the sentence has no other reading
  -- (the letters in use, which a reading must not bind again)
  let avoidVars : List Codes := st0.envBinders.map (·.name) ++ (st0.fixed.map (·.2.name)) ++
    (st0.globs.zipIdx.filter fun (_, i) => Elab.visibleIn st0 i).map (·.1.key)
  let undefinedAlt : Option Grammar.Sent := match s.ctx.kind with
    | .text => Grammar.undefinedOf s
    | _ => none
  if c.logConflict && s.toks.any (fun p => p.tok == .cmd w!"log") then
    let msg := w!"the article specifies a logarithm base. Write the base explicitly using $\\ln(x)/\\ln(b)$"
    { c with st := st0u, idx := c.idx + 1, outcomesRev := .failed ⟨E.finding, msg⟩ :: c.outcomesRev, proofs := incomplete ps }
  else if conflict then
    let msg := w!"two conventions give this notation different meanings. Use different symbols or remove one convention"
    { c with st := st0u, idx := c.idx + 1, outcomesRev := .failed ⟨E.finding, msg⟩ :: c.outcomesRev, proofs := incomplete ps }
  else if let some v := capturedVar then
    let name : Codes := match v with | .mvar ch => [ch] | .cmd nm => 92 :: nm | _ => []
    let msg : Codes := w!"a notation of the article binds $" ++ name ++ w!"$, and the formula it is written with here uses $" ++ name ++ w!"$ as well: the notation would capture it. Rename one of the two"
    { c with st := st0u, idx := c.idx + 1, outcomesRev := .failed ⟨E.finding, msg⟩ :: c.outcomesRev, proofs := incomplete ps }
  else
  -- (a trailing `, where $f$ is a NP` of a result binds a new letter, `Grammar.whereBinder`:
  -- not one that is bound here, which the binder would name again)
  -- (and a trailing `, where $y=e$` defines a new letter, not a variable of the sentence)
  let whereClash : List Codes :=
    (match s.ctx.kind with
     | .result _ =>
       let ls := Grammar.whereLetters s.toks
       if ls.isEmpty || (Grammar.parseSentence s).isSome then [] else ls.filter avoidVars.contains
     | _ => []) ++
    (Grammar.whereDefLetters s.toks).filter fun v =>
      st0.envBinders.any (·.name == v) || st0.fixed.any (·.2.name == v)
  if let some v := whereClash.head? then
    let msg : Codes := w!"$" ++ v ++ w!"$ is a variable here, and the where-clause would introduce it again: a where-clause introduces a new letter. For a condition on $" ++ v ++ w!"$, write it as a hypothesis (Suppose that …)"
    { c with st := st0u, idx := c.idx + 1, outcomesRev := .failed ⟨E.finding, msg⟩ :: c.outcomesRev, proofs := incomplete ps }
  else
  -- (a sentence of several parts: the sentences it is made of, if it has no other reading,
  -- or if its reading as a whole does not compile)
  let partsOf : Unit → Option (List (Sentence × Grammar.Sent)) := fun _ =>
    (Grammar.partsOf s).bind fun ps => ps.mapM fun p => (Grammar.parseSentence p).map (p, ·)
  -- (in a result, a sentence with nested indefinites, `The continuous image of a compact space
  -- is compact.`, that has no other reading: its reading with more variables, if it compiles)
  let inResult := match s.ctx.kind with | .result _ => true | _ => false
  let parsed : Option (List (Sentence × Grammar.Sent)) :=
    match (Grammar.parseSentence s).orElse fun _ => undefinedAlt with
    | some sent => some [(s, sent)]
    | none => partsOf ()
  -- (each sentence of another wording: its reading, or those of its parts)
  let reworded (ts : List PTok) : Option (List (Sentence × Grammar.Sent)) :=
    let p := { s with toks := ts }
    ((Grammar.parseSentence p).map fun sn => [(p, sn)]) <|>
    ((Grammar.partsOf p).bind fun ps => ps.mapM fun q => (Grammar.parseSentence q).map (q, ·)) <|>
    (if inResult then (Grammar.nestedAlts avoidVars p (st0.verbs.map (·.1))).head?.map fun sn => [(p, sn)] else none)
  -- (a sentence without a reading, or whose reading does not compile: the sentences of a
  -- freer wording that it is read through)
  let flex : Unit → List (List (Sentence × Grammar.Sent) × List PTok) := fun _ =>
    (Flex.definitionForms avoidVars s.toks ++ (Flex.definitionForms avoidVars asWritten).map (·.map finish)).eraseDups.filterMap (fun v =>
      (v.mapM reworded).map fun ps => (ps.flatten, [])) ++
    let ops : List (List Codes × Codes) := st0.ops.filterMap fun (nm, i) => (st0.globs[i]?).map fun g => (nm, g.key)
    (Flex.variants (st0.globs.map (·.key)) ops st0.forPrefixes st0.lastAttained s).filterMap fun (v, x) =>
      if Flex.coversDefinition (st0.globs.map (·.key)) s v then
        (v.mapM fun p => (Grammar.parseSentence p).map (p, ·)).map (·, x)
      else none
  -- (and the sentence with its verbs as words of modifiers of the vocabulary, `$f$ vanishes at
  -- $x$` as `$f$ is vanishing at $x$`: the last reading that is tried, `VerbForms`)
  -- (before it, and with it, the sentence with the categories of the vocabulary as names,
  -- `CategoryNames`)
  let catToks : Unit → Option (List PTok) := fun _ =>
    CategoryNames.read st0.vocab (match (Elab.categoryClasses st0).1 with | .ok c => c | .error _ => []) stdToks
  let verbAlt : Unit → List (List (Sentence × Grammar.Sent) × List PTok) := fun _ =>
    let cats := (catToks ()).toList
    (cats ++ ((cats ++ [stdToks]).filterMap (VerbForms.read st0.vocab))).flatMap fun ts =>
      let sv := { s with toks := finish ts }
      let whole : Option (List (Sentence × Grammar.Sent)) := (Grammar.parseSentence sv).map fun sn => [(sv, sn)]
      let parts : Option (List (Sentence × Grammar.Sent)) :=
        (Grammar.partsOf sv).bind fun ps => ps.mapM fun p => (Grammar.parseSentence p).map (p, ·)
      (whole.toList ++ parts.toList).map (·, [])
  -- (the other wordings of a statement, `Leanify/Wording.lean`: as it is, and in the standard forms
  -- of what an author writes. They come after every older alternative, so that a sentence that
  -- was read before keeps its reading)
  let statementAlt : Unit → List (List (Sentence × Grammar.Sent) × List PTok) := fun _ =>
    let statements := if inResult then Flex.statementForms avoidVars s.toks
      else if s.ctx.kind == .text then Flex.hypothesisForms (Flex.sentenceBody s.toks) else []
    let written := if inResult then Flex.statementForms avoidVars asWritten else []
    (statements ++ (statements ++ written).map (·.map finish)).eraseDups.filterMap fun v =>
      (v.mapM reworded).map fun ps => (ps.flatten, [])
  let nestedPre : Unit → List Grammar.Sent := fun _ => if inResult then Grammar.nestedAlts avoidVars s (st0.verbs.map (·.1)) else []
  let parsed := match parsed with
    | some p => some p
    | none => if (flex ()).isEmpty && (nestedPre ()).isEmpty && (verbAlt ()).isEmpty && (statementAlt ()).isEmpty then none else some []
  match parsed with
  | none => { c with st := st0u, idx := c.idx + 1, outcomesRev := .prose :: c.outcomesRev, proofs := incomplete ps }
  | some parts =>
    let sent : Grammar.Sent := match parts with
      | [(_, sn)] => sn
      | _ => .constDefs none [] []
    let sc : SentCtx := ⟨s.ctx, (envs.lookup s.ctx.proves).getD 0, c.idx⟩
    let one (part : Sentence) (sent : Grammar.Sent) (ptoks0 : List PTok) (alts : List Grammar.Sent) :
        M (List Nat × List Nat) := do
        -- (a finding about the sentence that was found before its reading)
        if let some msg := (← get).pendingFinding then fail E.finding msg
        -- (the products of types of the result that the sentence writes: bound before it)
        Compile.bindProducts (s.ctx.kind == EnvKind.text) ptoks0
        let before ← get
        let explicit := ptoks0.any (·.tok == .cmd w!"coloneqq")
        let primary : M (List Nat × List Nat) := match sent with
          | .notation k rhs => Compile.notationDef ptoks0 k rhs
          -- `We write $L$ for the WORDS`: a notation for an operation of the vocabulary, or
          -- else a description
          | .defDesc _ _ _ _ _ (some (k, rhs)) => do
            let st ← get
            -- (`$C^\top(u,v)\coloneqq C(v,u)$ denotes the transpose of $C$`: the article's own
            -- formula comes first, whatever notion of the vocabulary has these words)
            if explicit then
              tryCatch (Compile.sentence sc sent) fun e => do
                set st
                tryCatch (Compile.notationDef ptoks0 k rhs) fun _ => do set st; throw e
            else
            tryCatch (Compile.notationDef ptoks0 k rhs) fun _ => do
              set st
              Compile.sentence sc sent
          | _ => Compile.sentence sc sent
        -- (if no reading of the sentence compiles: its other readings in turn, the quantity it
        -- names, undefined, first)
        let (ds, cs) ← tryCatch primary fun e =>
          match sent with
          | .undefined .. => throw e
          | _ =>
            let rec others : List Grammar.Sent → M (List Nat × List Nat)
              | [] => throw e
              | alt :: rest => do
                set before
                -- (a finding about the quantity says more than the reading that failed)
                tryCatch (Compile.sentence sc alt) fun e' =>
                  if e'.code == E.finding && rest.isEmpty then throw e' else others rest
            others alts
        -- a definition made under hypotheses takes those about its variables
        Compile.defsUnderHyps sc ds
        -- the introduction of a definition (`For a copula $C$, …`), for later definitions
        -- about its letters
        if !ds.isEmpty then
          match Flex.forPrefix part.toks with
          | some pre => modify fun st => { st with forPrefixes := pre :: st.forPrefixes }
          | none => pure ()
        match sent with
        | .claims _ _ _ | .claimsContra _ _ _ =>
          -- labels of displays in the sentence, and of the enclosing result, name its claims
          let ls := part.toks.filterMap fun p => match p.tok with | .ref .label l => some l | _ => none
          let ls := match s.ctx.kind with
            | .result _ => if s.ctx.label.isEmpty then ls else s.ctx.label :: ls
            | _ => ls
          Compile.addLabels ls cs false
        | .defNotion .. | .defRelNotion .. | .defVerb .. =>
          -- the displays of a notion's definition: citing them cites the definition
          let ls := part.toks.filterMap fun p => match p.tok with | .ref .label l => some l | _ => none
          Compile.addLabels ls [] true
        | _ => pure ()
        pure (ds, cs)
    -- the parts one after the other, each with the notations of the parts before it
    let runParts (parts : List (Sentence × Grammar.Sent)) : M (List Nat × List Nat) := do
      let n0 := st0.templates.length
      let mut ds : List Nat := []
      let mut cs : List Nat := []
      for (p, sn) in parts do
        let newT := (← get).templates.drop n0
        let (p, sn) := if newT.isEmpty || Notation.declares p.toks then (p, sn) else
          let p' := { p with toks := Notation.rewriteAll newT p.toks }
          match Grammar.parseSentence p' with
          | some sn' => (p', sn')
          | none => (p, sn)
        let st1 ← get
        -- (`… and let $B$ be the set of all $x\in A$ such that CLAUSE`: the reading of such a
        -- set where the part's own reading does not compile)
        let (d, cl) ← tryCatch (one p sn p.toks (if inResult then Grammar.setSuchAlt p else [])) fun e => do
          set st1
          -- (a part that does not compile may itself be made of sentences: `Assume that
          -- $a>0$ and let $n$ be an integer such that $n>a$.`)
          match (Grammar.partsOfAt 0 p).bind fun qs => qs.mapM fun q => (Grammar.parseSentence q).map (q, ·) with
          | some sub@(_ :: _ :: _) =>
            let mut d' : List Nat := []
            let mut c' : List Nat := []
            for (q, sq) in sub do
              let (a, b) ← one q sq q.toks []
              d' := d' ++ a
              c' := c' ++ b
            pure (d', c')
          | _ => throw e
        ds := ds ++ d
        cs := cs ++ cl
      pure (ds, cs)
    let tryFlex (e : Err) : M (List Nat × List Nat) := do
      let st ← get
      -- (a finding about a category of the vocabulary that the sentence names says more than the
      -- reading of the words without it)
      let cat := (catToks ()).isSome
      let rec go : List (List (Sentence × Grammar.Sent) × List PTok) → Err → M (List Nat × List Nat)
        | [], e => do
          set st
          match CategoryNames.unknown ((catToks ()).getD stdToks) with
          | some msg => fail E.finding msg
          | none => throw e
        | (v, x) :: rest, e => do
          set st
          tryCatch (do
            let r ← runParts v
            unless x.isEmpty do modify fun st => { st with lastAttained := x }
            pure r) fun e' => go rest (if cat && e'.code == E.finding then e' else e)
      go (flex () ++ verbAlt () ++ statementAlt ()) e
    -- (the readings with nested indefinites of a sentence without a reading of its own, or
    -- whose parts do not compile; then the freer wordings)
    let tryNested (e : Err) : M (List Nat × List Nat) := do
      let st ← get
      match nestedPre () with
      | sn :: rest => tryCatch (one s sn toks0 rest) fun _ => do set st; tryFlex e
      | [] => tryFlex e
    let labelled : M (List Nat × List Nat) :=
      match parts with
      | [] => tryNested ⟨E.prose, []⟩
      | [(_, sn)] => do
        let st ← get
        let alts : List Grammar.Sent := [((undefinedAlt.orElse fun _ => Grammar.thatIsSentence s).orElse
          fun _ => Grammar.defAlt s).orElse fun _ => Grammar.denoteAlt s].filterMap id ++ Grammar.nestedAlts avoidVars s (st0.verbs.map (·.1))
        tryCatch (one s sn toks0 alts) fun e =>
          match partsOf () with
          | some ps@(_ :: _ :: _) => do
            set st
            tryCatch (runParts ps) fun _ => do
              set st
              tryFlex e
          | _ => do
            set st
            tryFlex e
      | _ => do
        let st ← get
        tryCatch (runParts parts) fun e => do
          set st
          tryNested e
    let (r, st) := labelled.run.run st0
    match r with
    | .ok (ds, cs) =>
      let ps := ps.map fun p => if p.env == s.ctx.env then
        { p with steps := st.proofSteps, cites := st.proofCites } else p
      let saved := (s.ctx.env, st.envBinders) :: st.resultBinders.filter (·.1 != s.ctx.env)
      let st := match s.ctx.kind with
        | .result _ =>
          let savedHyps := (s.ctx.env, st.envHyps) :: st.resultHyps.filter (·.1 != s.ctx.env)
          -- the statement, for the hypothesis of an induction in the proof: the clauses
          -- of its claims, if they are claims about the variables of the result alone
          -- (the binders of the sentence, `For every positive integer $n$, …`, are variables
          -- of the result; a hypothesis among them, `If $x>0$, …`, is not kept here)
          let rec binder : Nat → Bind → Bool
            | _, .every _ _ | _, .noun _ => true
            | f + 1, .many bs => bs.all (binder f)
            | _, _ => false
          let plain : Option (List Clause) := match sent with
            | .claims topic binds cls =>
              if binds.all (binder 4) && topic == Topic.none && cls.all (fun c => c.binds.isEmpty && c.defs.isEmpty)
              then some (cls.map (·.clause)) else none
            | _ => if cs.isEmpty then some [] else none
          let stmt : Option (List Clause) := match st.resultStmts.lookup s.ctx.env, plain with
            | none, p => p
            | some (some old), some new => some (old ++ new)
            | _, _ => none
          let savedStmts := (s.ctx.env, stmt) :: st.resultStmts.filter (·.1 != s.ctx.env)
          { st with resultBinders := saved, resultHyps := savedHyps, resultStmts := savedStmts }
        | _ => st
      -- the subject of an unread notion is kept, and the sentence stays prose
      let o : Outcome := match sent with
        | .notionSubject _ => .prose
        | _ => .compiled ds cs
      { st, idx := c.idx + 1, outcomesRev := o :: c.outcomesRev, proofs := ps }
    | .error e =>
      -- An inclusion sign that no convention of the article resolves: if the sentence is
      -- read, or stops elsewhere, with `\subseteq` in its place, the sign is what stopped
      -- it, whatever name it stopped at first (`\supp u\subset K`: not `supp`).
      let resolved (sign to : Codes) : Bool :=
        s.toks.any (fun p => p.math && p.tok == .cmd sign) &&
        (let s' := { s with toks := s.toks.map fun p =>
            if p.math && p.tok == .cmd sign then { p with tok := .cmd to } else p }
         match Grammar.parseSentence s' with
         | some sent' =>
           match ((Compile.sentence sc sent').run.run st0).1 with
           | .ok _ => true
           | .error e' => e' != e
         | none => false)
      let e : Err :=
        if e.code == E.prose || e.detail == w!"\\subset" || e.detail == w!"\\supset" then e
        else if resolved w!"subset" w!"subseteq" then ⟨E.undefined, w!"\\subset"⟩
        else if resolved w!"supset" w!"supseteq" then ⟨E.undefined, w!"\\supset"⟩
        else e
      -- A noun that the article or its vocabulary know is not what stopped the sentence.
      let e : Err := if e.code == E.noun then nounFinding st0.vocab st0.nouns e else e
      -- A sentence of the text that is read only through `, that is,` (its formal
      -- restatement) stays prose if that restatement does not compile.
      let isText : Bool := match s.ctx.kind with | .text => true | _ => false
      let thatIsOnly : Bool := isText && (Grammar.parseSentence s).isSome &&
        (Grammar.parseSentence (noThatIs s)).isNone
      -- A step of a proof about a letter that the proof introduces in words (`On this
      -- rectangle, …`), or with a placeholder (`$\Delta(1-w,\cdot)\ge0$`), is not read.
      -- (a letter with an argument, `$t(x)$`, is a symbol that should be defined)
      let applied (c : Nat) (ts : List PTok) : Bool :=
        (ts.zip (ts.drop 1)).any fun (a, b) => a.tok == .mvar c && b.tok == .msym 40
      let proofLocal : Bool := (match s.ctx.kind with | .proof => true | _ => false) &&
        e.code == E.undefined && (e.detail == w!"\\cdot" ||
          (match e.detail with | [c] => !applied c s.toks | _ => false))
      let o : Outcome := if e.code == E.prose || thatIsOnly || proofLocal then .prose else .failed e
      { c with st := st0u, idx := c.idx + 1, outcomesRev := o :: c.outcomesRev, proofs := incomplete ps }

/-! ## Nouns of the article for tuples

`A dynamical system is a pair $(X,T)$ where $X$ is a compact metric space and $T\colon X\to X$
is a continuous map.` names a list of binders. A later sentence that binds a tuple by the
noun, `Let $(Y,S)$ be a dynamical system.`, `For every dynamical system $(Y,S)$, …`, is read
as the sentence that binds the components one by one, with the names of the tuple in place
of those of the definition: `Let $Y$ be a compact metric space and let $S\colon Y\to Y$ be a
continuous map.` The definition is read only if that sentence is read with its own names. -/

namespace Tuples

def isWord (p : PTok) (w : Codes) : Bool :=
  !p.math && (match p.tok with | .word v => Grammar.lower v == w | _ => false)

/-- The words `ws` at the start of `ts`: the rest. -/
def words : List Codes → List PTok → Option (List PTok)
  | [], ts => some ts
  -- (a hyphen between two words is a word of the name: `self-map`)
  | w :: ws, t :: ts => if isWord t w || (w == w!"-" && !t.math && t.tok == Tok.punct 45) then words ws ts else none
  | _ :: _, [] => none

def anyWords (wss : List (List Codes)) (ts : List PTok) : Option (List PTok) :=
  wss.findSome? fun ws => words ws ts

/-- A formula at the start of `ts`: what is between its dollars, and the rest. -/
def mathSeg : List PTok → Option (List PTok × List PTok)
  | t :: ts =>
    if t.tok != Tok.mopen then none else
    let inner := ts.takeWhile (·.tok != Tok.mclose)
    match ts.drop inner.length with
    | _ :: rest => some (inner, rest)
    | [] => none
  | [] => none

/-- The parts of `ts` between its commas outside brackets. -/
def commaGroups : List PTok → Nat → List Tok → List (List Tok) → List (List Tok)
  | [], _, cur, acc => (cur.reverse :: acc).reverse
  | t :: ts, d, cur, acc =>
    match t.tok with
    | Tok.msym 44 => if d == 0 then commaGroups ts d [] (cur.reverse :: acc) else commaGroups ts d (t.tok :: cur) acc
    | Tok.msym 40 | Tok.msym 91 | Tok.lbrace => commaGroups ts (d + 1) (t.tok :: cur) acc
    | Tok.msym 41 | Tok.msym 93 | Tok.rbrace => commaGroups ts (d - 1) (t.tok :: cur) acc
    | _ => commaGroups ts d (t.tok :: cur) acc

/-- The names of a tuple `(X,T)`: what is between its parentheses, part by part. -/
def tupleNames (inner : List PTok) : Option (List (List Tok)) :=
  match inner, inner.getLast? with
  | o :: rest, some c =>
    if o.tok != Tok.msym 40 || c.tok != Tok.msym 41 then none else
    let gs := commaGroups rest.dropLast 0 [] []
    if gs.length < 2 || gs.any (·.isEmpty) then none else some gs
  | _, _ => none

/-- Does the formula `inner` start with the name `n` (the name alone, or the name with a
signature or an argument after it)? -/
def startsWith (inner : List PTok) (n : List Tok) : Bool :=
  (inner.take n.length).map (·.tok) == n &&
    (match (inner.drop n.length).head? with
      | none => true
      | some t => match t.tok with
        | Tok.msym 58 | Tok.msym 40 => true
        | Tok.cmd c => c == w!"colon" || c == w!"in"
        | _ => false)

/-- The words at the start of `ts` (also with a hyphen between them): they, lowered, and the
rest. -/
def takeWords : Nat → List PTok → List Codes → List Codes × List PTok
  | 0, ts, acc => (acc.reverse, ts)
  | _ + 1, [], acc => (acc.reverse, [])
  | f + 1, t :: ts, acc =>
    if t.math then (acc.reverse, t :: ts) else
    match t.tok with
    | Tok.word w => takeWords f ts (Grammar.lower w :: acc)
    | Tok.punct 45 => if acc.isEmpty then (acc.reverse, t :: ts) else takeWords f ts (w!"-" :: acc)
    | _ => (acc.reverse, t :: ts)

def wordToks (ws : List Codes) (pos : Nat) : List PTok :=
  ws.map fun w => if w == w!"-" then ⟨Tok.punct 45, pos, false⟩ else ⟨Tok.word w, pos, false⟩

/-- The items of what a definition says of the components, each written as `$c$ is a NP
[with …]` or `$c\colon …$ satisfies …`: for each component its noun phrase. -/
def predItems (comps : List (List Tok)) : Nat → List PTok → List (List Tok × List PTok × List PTok × List PTok) →
    Option (List (List Tok × List PTok × List PTok × List PTok))
  | 0, _, _ => none
  | f + 1, ts, acc =>
    -- (what joins two items)
    let ts := match ts with
      | a :: b :: rest => if a.tok == Tok.punct 44 && isWord b w!"and" then rest else if isWord a w!"and" || a.tok == Tok.punct 44 then b :: rest else ts
      | _ => ts
    match ts with
    | [] => some acc.reverse
    | [t] => if t.tok == Tok.punct 46 then some acc.reverse else none
    | _ =>
      match mathSeg ts with
      | none => none
      | some (inner, r) =>
        match comps.find? (startsWith inner) with
        | none => none
        | some n =>
          -- (the tokens up to the next item: a formula that starts with a component, then
          -- `is` or `satisfies`)
          let isHead (ts : List PTok) : Bool := match mathSeg ts with
            | some (i, a :: _) => comps.any (startsWith i) &&
                (isWord a w!"is" || isWord a w!"satisfies" || i.any (fun (t : PTok) => t.tok == Tok.cmd w!"in"))
            | _ => false
          let rec upTo : Nat → List PTok → List PTok → List PTok × List PTok
            | 0, ts, cur => (cur.reverse, ts)
            | _ + 1, [], cur => (cur.reverse, [])
            | g + 1, t :: ts, cur =>
              if (isWord t w!"and" || t.tok == Tok.punct 44) && (isHead ts || (match ts with
                  | b :: ts' => isWord b w!"and" && isHead ts'
                  | [] => false)) then (cur.reverse, t :: ts)
              else if t.tok == Tok.punct 46 && ts.isEmpty then (cur.reverse, [t])
              else upTo g ts (t :: cur)
          let (body, rest) := upTo (r.length + 1) r []
          let item : Option (List PTok × List PTok) :=
            match body with
            -- (`$\rho\in X$`: an element, bound by the formula alone)
            | [] => if inner.any (fun (t : PTok) => t.tok == Tok.cmd w!"in") then some ([], []) else none
            | v :: b =>
              if isWord v w!"is" then
                let b := (anyWords [[w!"a"], [w!"an"]] b).getD b
                let (ws, cond) := takeWords (b.length + 1) b []
                let stop := ws.findIdx? fun w => [w!"with", w!"such", w!"satisfying", w!"where"].contains w
                let (np, more) := match stop with
                  | some i => (ws.take i, wordToks (ws.drop i) v.pos ++ cond)
                  | none => (ws, cond)
                if np.isEmpty then none else
                -- (the condition after the noun, as `with …`)
                let cond := match anyWords [[w!"such", w!"that"], [w!"satisfying"], [w!"with"], [w!"where"]] more with
                  | some c => if c.isEmpty then [] else wordToks [w!"with"] v.pos ++ c
                  | none => more
                if !cond.isEmpty && !(cond.head?.any fun t => isWord t w!"with") then none else
                some (wordToks np v.pos, cond)
              else if isWord v w!"satisfies" then
                -- (a map given by its signature)
                if inner.any (fun (t : PTok) => t.tok == Tok.msym 58 || t.tok == Tok.cmd w!"colon") && !b.isEmpty then
                  some (wordToks [w!"map"] v.pos, wordToks [w!"with"] v.pos ++ b)
                else none
              else none
          match item with
          | none => none
          | some (np, cond) => predItems comps f rest ((n, np, inner, cond) :: acc)

/-- The items written as noun phrases, `a compact metric space $X$ and a continuous map
$T\colon X\to X$ [with …]`. -/
def nounItems (comps : List (List Tok)) : Nat → List PTok → List (List Tok × List PTok × List PTok × List PTok) →
    Option (List (List Tok × List PTok × List PTok × List PTok))
  | 0, _, _ => none
  | f + 1, ts, acc =>
    let ts := match ts with
      | a :: b :: rest => if a.tok == Tok.punct 44 && isWord b w!"and" then rest else if isWord a w!"and" || a.tok == Tok.punct 44 then b :: rest else ts
      | _ => ts
    match ts with
    | [] => some acc.reverse
    | [t] => if t.tok == Tok.punct 46 then some acc.reverse else none
    | _ =>
      match anyWords [[w!"a"], [w!"an"]] ts with
      | none => none
      | some r =>
        let (ws, r1) := takeWords (r.length + 1) r []
        if ws.isEmpty then none else
        match mathSeg r1 with
        | none => none
        | some (inner, r2) =>
          match comps.find? (startsWith inner) with
          | none => none
          | some n =>
            let isHead (ts : List PTok) : Bool := match anyWords [[w!"a"], [w!"an"]] ts with
              | some r => (match mathSeg (takeWords (r.length + 1) r []).2 with
                | some (i, _) => comps.any (startsWith i)
                | none => false)
              | none => false
            let rec upTo : Nat → List PTok → List PTok → List PTok × List PTok
              | 0, ts, cur => (cur.reverse, ts)
              | _ + 1, [], cur => (cur.reverse, [])
              | g + 1, t :: ts, cur =>
                if (isWord t w!"and" || t.tok == Tok.punct 44) && (isHead ts || (match ts with
                    | b :: ts' => isWord b w!"and" && isHead ts'
                    | [] => false)) then (cur.reverse, t :: ts)
                else if t.tok == Tok.punct 46 && ts.isEmpty then (cur.reverse, [t])
                else upTo g ts (t :: cur)
            let (more, rest) := upTo (r2.length + 1) r2 []
            let pos := (inner.head?.map (·.pos)).getD 0
            let cond := match anyWords [[w!"such", w!"that"], [w!"satisfying"], [w!"with"]] more with
              | some c => if c.isEmpty then [] else wordToks [w!"with"] pos ++ c
              | none => more
            -- (after the name: a condition, or what the noun takes after its object, `a
            -- vector space $V$ over $K$`)
            let tails : List Codes := [w!"with", w!"over", w!"of", w!"on", w!"in", w!"from", w!"to"]
            if !cond.isEmpty && !(cond.head?.any fun t => tails.any (isWord t)) then none else
            nounItems comps f rest ((n, wordToks ws pos, inner, cond) :: acc)

def kinds : List (List Codes) := [[w!"pair"], [w!"triple"], [w!"tuple"], [w!"quadruple"], [w!"triplet"]]

/-- The noun for a tuple that a sentence defines, if it is such a definition; or why the
definition is not read (its form is one for a tuple, and it does not say what each
component is). -/
def define? (ts : List PTok) : Option (Sum Codes TupleNoun) := do
  let r ← anyWords [[w!"a"], [w!"an"]] ts
  let items (comps : List (List Tok)) (r : List PTok) : Option (List (List Tok × List PTok × List PTok × List PTok)) :=
    predItems comps (r.length + 1) r [] <|> nounItems comps (r.length + 1) r []
  let (name, comps, its) ← (do
      -- `A NAME is a pair $(X,T)$ where|such that|consisting of ITEMS.`
      let (name, r1) := takeWords (r.length + 1) r []
      let i ← name.findIdx? (· == w!"is")
      let nm := name.take i
      if nm.isEmpty || kinds.contains nm then none
      let after := (name.drop (i + 1))
      let after := match after with | a :: rest => if a == w!"a" || a == w!"an" then rest else after | [] => after
      if !kinds.contains after then none
      let (inner, r2) ← mathSeg r1
      let comps ← tupleNames inner
      let r2 := match r2 with | c :: rest => if c.tok == Tok.punct 44 then rest else r2 | [] => r2
      let r3 ← anyWords [[w!"where"], [w!"such", w!"that"], [w!"in", w!"which"], [w!"consisting", w!"of"], [w!"with"], [w!"of"]] r2
      some (nm, comps, items comps r3)) <|>
    (do
      -- `A pair $(X,T)$ is called a NAME if ITEMS.`
      let (kd, r1) := takeWords (r.length + 1) r []
      if !kinds.contains kd then none
      let (inner, r2) ← mathSeg r1
      let comps ← tupleNames inner
      let r3 ← anyWords [[w!"is", w!"called"], [w!"is", w!"said", w!"to", w!"be"]] r2
      let r3 := (anyWords [[w!"a"], [w!"an"]] r3).getD r3
      let (name, r4) := takeWords (r3.length + 1) r3 []
      let i ← name.findIdx? fun w => [w!"if", w!"when", w!"whenever", w!"provided"].contains w
      let nm := name.take i
      if nm.isEmpty then none
      let tail := name.drop (i + 1)
      if !(tail.isEmpty || tail == [w!"that"]) then none
      some (nm, comps, items comps r4)) <|>
    (do
      -- `A NAME $(X,T)$ consists of ITEMS.`
      let (nm, r1) := takeWords (r.length + 1) r []
      if nm.isEmpty || kinds.contains nm then none
      let (inner, r2) ← mathSeg r1
      let comps ← tupleNames inner
      let r3 ← anyWords [[w!"consists", w!"of"]] r2
      some (nm, comps, items comps r3))
  let said : Codes := name.foldl (fun (acc : Codes) w => if acc.isEmpty || w == w!"-" || acc.getLast? == some 45 then acc ++ w else acc ++ [32] ++ w) []
  let why : Codes := w!"the definition of \"" ++ said ++ w!"\" for a tuple of " ++ (Nat.toDigits 10 comps.length).map Char.toNat ++
    w!" objects is read where it says what each of them is, one after the other: $X$ is a NP (a NP $X$), $T\\colon X\\to X$ is a NP, $x\\in X$, each with a condition after `with` at most"
  match its with
  | none => some (.inl why)
  | some its =>
    -- each component has its noun phrase, once
    if !(comps.all fun n => (its.filter (·.1 == n)).length == 1) || its.length != comps.length then some (.inl why) else
    -- (the binders in the order in which the definition states them: a map after the spaces
    -- of its signature)
    some (.inr { name, comps, parts := its.map fun (_, np, inner, cond) => (np, inner, cond) })

/-- The tokens `ts` of a formula with the names `new` in place of the names `old` (name by
name), at the position `pos`. -/
def rename (old new : List (List Tok)) (pos : Nat) : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    match (old.zip new).find? fun (o, _) => !o.isEmpty && ((t :: ts).take o.length).map (·.tok) == o with
    | some (o, n) =>
      (if t.math || t.tok != Tok.mopen then n.map fun k => (⟨k, pos, true⟩ : PTok) else []) ++ rename old new pos f ((t :: ts).drop o.length)
    | none => { t with pos := pos } :: rename old new pos f ts

def article (ws : List PTok) (pos : Nat) : List PTok :=
  match ws.head?.map (·.tok) with
  | some (Tok.word w) => if [97, 101, 105, 111, 117].contains (w.headD 0) then wordToks [w!"an"] pos else wordToks [w!"a"] pos
  | _ => wordToks [w!"a"] pos

/-- The sentence that binds the components of the noun `n` by `Let`, named `new` in the
order of its definition: `Let $Y$ be a compact metric space and let $S\colon Y\to Y$ be a
continuous map`. -/
def letToks (n : TupleNoun) (new : List (List Tok)) (pos : Nat) : List PTok :=
  let ren (ts : List PTok) : List PTok := rename n.comps new pos (ts.length + 1) ts
  let each := n.parts.map fun (np, inner, cond) =>
    wordToks [w!"let"] pos ++ [⟨Tok.mopen, pos, true⟩] ++ ren inner ++ [⟨Tok.mclose, pos, true⟩] ++
      (if np.isEmpty then [] else wordToks [w!"be"] pos ++ article np pos ++ np.map (fun (t : PTok) => { t with pos := pos })) ++ ren cond
  (each.intersperse (wordToks [w!"and"] pos)).flatten

/-- The binders `every NP $Y$ and every NP $S\colon Y\to Y$` of the components. -/
def quantToks (n : TupleNoun) (q : Codes) (new : List (List Tok)) (pos : Nat) : List PTok :=
  let ren (ts : List PTok) : List PTok := rename n.comps new pos (ts.length + 1) ts
  let each := n.parts.map fun (np, inner, cond) =>
    wordToks [q] pos ++ np.map (fun (t : PTok) => { t with pos := pos }) ++ [⟨Tok.mopen, pos, true⟩] ++ ren inner ++ [⟨Tok.mclose, pos, true⟩] ++ ren cond
  (each.intersperse (wordToks [w!"and"] pos)).flatten

/-- A sentence with the tuples that it binds by a noun of the article bound component by
component: `Let $(Y,S)$ be a NAME`, `every|each|any NAME $(Y,S)$`, `all NAMEs $(Y,S)$`. The
tuple lists its components as the tuple of the definition does. -/
def expand (nouns : List TupleNoun) : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    let hit : Option (List PTok × List PTok) := nouns.findSome? fun n =>
      -- `Let $(Y,S)$ be a NAME`
      (do
        let r ← words [w!"let"] (t :: ts)
        let (inner, r1) ← mathSeg r
        let new ← tupleNames inner
        if new.length != n.comps.length then none
        let r2 ← anyWords [[w!"be", w!"a"], [w!"be", w!"an"]] r1
        let r3 ← words n.name r2
        some (letToks n new t.pos, r3)) <|>
      -- `every NAME $(Y,S)$`
      (do
        let (q, r) ← [w!"every", w!"each", w!"any"].findSome? fun q => (words [q] (t :: ts)).map fun r => (q, r)
        let r1 ← words n.name r
        let (inner, r2) ← mathSeg r1
        let new ← tupleNames inner
        if new.length != n.comps.length then none
        some (quantToks n q new t.pos, r2)) <|>
      -- `all NAMEs $(Y,S)$`
      (do
        let r ← words [w!"all"] (t :: ts)
        let plural := match n.name.reverse with
          | l :: rest => (rest.reverse ++ [l ++ [115]])
          | [] => []
        let r1 ← words plural r
        let (inner, r2) ← mathSeg r1
        let new ← tupleNames inner
        if new.length != n.comps.length then none
        some (quantToks n w!"every" new t.pos, r2))
    match hit with
    | some (repl, rest) => repl ++ expand nouns f rest
    | none => t :: expand nouns f ts

/-- The noun for a tuple whose words the sentence still has (after `expand`): a use of the
noun that binds no tuple by it. -/
def mentions (nouns : List TupleNoun) : Nat → List PTok → Option TupleNoun
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, t :: ts =>
    match nouns.find? fun n => (words n.name (t :: ts)).isSome with
    | some n => some n
    | none => mentions nouns f ts

end Tuples

open Compile in
/-- The sets among the letters `gs` that the scope of the sentence `s` has bound as sets of
objects of a type of the article: subsets of a type that it binds, sets of such subsets, sets
of maps of it. (A set of numbers is not among them: a function on it is one of numbers.) -/
def domainCands (s : Sentence) (c0 : CState) (gs : List Codes) : List Codes :=
  let inScope : List BindInfo := (if c0.st.proofEnv == s.ctx.env then c0.st.envBinders else []) ++ c0.st.fixedAt s.ctx.sec
  gs.filter fun g =>
    match inScope.find? fun (b : BindInfo) => b.name == g with
    | some b => (match b.ty with
      | .fn el .prop => el.bound
      | _ => false)
    -- (a set that a formula names, `Let $S=\{x\in X:f(x)=x\}$.`: a definition of the
    -- article. The binder of the domain says whether it is a set of such objects)
    | none => c0.st.globs.any fun (gl : Glob) => gl.key == g && !gl.family

open Compile in
/-- Has the result of the sentence `s` bound the domain of the set `g`? -/
def domainBound (s : Sentence) (c0 : CState) (g : Codes) : Bool :=
  c0.st.proofEnv == s.ctx.env && c0.st.envBinders.any (fun (b : BindInfo) => b.name == 92 :: Notation.domainName g)

open Compile in
/-- The state `c0` with the domains of the sets `cands` (`domainCands`) bound in the result
of the sentence `s`, where it has not bound them yet: the binder of each is read as a
sentence of its own (`Notation.domainBinder`), which leaves no outcome. -/
def bindDomains (envs : List (Codes × Nat)) (s : Sentence) (c0 : CState) (cands : List Codes) (pos : Nat) : CState :=
  cands.foldl (fun (c' : CState) (g : Codes) =>
    if domainBound s c' g then c' else
    let b := compileOneWith true envs c' { s with toks := Notation.domainBinder g pos }
    match b.outcomesRev.head? with
    | some (.compiled _ _) =>
      -- (the structures that the domain has from the type of its objects, with which
      -- `Elab.bindType` has bound it: the binder says of each that it is the one from that
      -- type, `Elab.domainInduced`)
      let name : Codes := 92 :: Notation.domainName g
      let st := b.st
      let envBinders := st.envBinders.map fun (bi : BindInfo) =>
        match bi.name == name, bi.ty, bi.pred with
        | true, .kind k, some (.lam t d body) =>
          (match ((Elab.domainInduced k).run.run st).1 with
          | .ok hs => { bi with pred := some (.lam t d (hs.foldl (fun acc h => if acc.conjuncts.contains h then acc else Tm.and acc h) body)) }
          | .error _ => bi)
        | _, _, _ => bi
      { b with st := { st with envBinders }, idx := c'.idx, outcomesRev := c'.outcomesRev, proofs := c'.proofs }
    | _ => c') c0

open Compile in
/-- Compile one sentence. A letter that the running text has bound and that the sentence
uses is a variable of its result; where the sentence binds that letter itself (`For every
group $G$, …` after `Let $G$ be a ring.` in the text), it is read without the one of the
text. -/
def compileOneBody (envs : List (Codes × Nat)) (c : CState) (s : Sentence) : CState :=
  -- a noun of the article for a tuple (`A dynamical system is a pair $(X,T)$ where …`): the
  -- definition is read if the sentence that binds its components one by one is, in a
  -- result of its own, which leaves no trace
  let tuple : Option (Sum Codes TupleNoun) := if s.ctx.kind == .proof then none else Tuples.define? s.toks
  match tuple with
  | some (.inl why) => { c with idx := c.idx + 1, outcomesRev := .failed ⟨E.finding, why⟩ :: c.outcomesRev }
  | some (.inr n) =>
    let pos := (s.toks.head?.map (·.pos)).getD 0
    let probe : Sentence := { s with
      toks := Tuples.letToks n n.comps pos ++ [⟨Tok.punct 46, pos, false⟩],
      ctx := { s.ctx with kind := .result w!"lemma", env := Elab.everySection, label := [], proves := [], items := [] } }
    let r := compileOneWith true envs c probe
    match r.outcomesRev.head? with
    | some (.compiled _ _) =>
      { c with st := { c.st with tupleNouns := n :: c.st.tupleNouns.filter (·.name != n.name) }, idx := c.idx + 1,
               outcomesRev := .compiled [] [] :: c.outcomesRev }
    | some o => { c with idx := c.idx + 1, outcomesRev := o :: c.outcomesRev }
    | none => { c with idx := c.idx + 1, outcomesRev := .prose :: c.outcomesRev }
  | none =>
  -- (a tuple bound by such a noun: its components, bound one by one)
  let s := if c.st.tupleNouns.isEmpty then s else { s with toks := Tuples.expand c.st.tupleNouns (s.toks.length + 1) s.toks }
  let r := compileOneWith true envs c s
  let r := match r.outcomesRev.head? with
    | some (.failed e) => if e.code == E.shadow then compileOneWith false envs c s else r
    | _ => r
  -- (`Assume $a,b\in A$ and $φ$.` of letters that are not bound: as `Let`)
  let r := match r.outcomesRev.head?, Notation.assumeAsLet s.toks with
    | some (.compiled _ _), _ => r
    | some _, some toks =>
      let r2 := compileOneWith true envs c { s with toks := toks }
      (match r2.outcomesRev.head? with
      | some (.compiled _ _) => r2
      | _ => r)
    | _, _ => r
  -- (`Let $V$ be a vector space.`: over a field of its own)
  let overs := c.st.vocab.generic.kinds.filterMap fun n => if n.argDefault.isEmpty then none else
    some (n.sing.filterMap (fun i => match i with | .w w => some w | _ => none), n.argDefault)
  let r := match r.outcomesRev.head?, (if overs.isEmpty then none else Notation.overDefault overs s.toks) with
    | some (.compiled _ _), _ => r
    | some _, some toks =>
      let r2 := compileOneWith true envs c { s with toks := toks }
      (match r2.outcomesRev.head? with
      | some (.compiled _ _) => r2
      | _ => r)
    | _, _ => r
  -- (`an $n\times n$ matrix over $R$`: a square matrix indexed by a finite type with `n`
  -- elements, which the result binds before this sentence, once for each `n`)
  let r := match r.outcomesRev.head?, (if s.ctx.kind == EnvKind.text then none else Notation.matrixSizes 8 s.toks []) with
    | some (.compiled _ _), _ => r
    | some _, some (toks, sizes) =>
      let pos := (s.toks.head?.map fun (p : PTok) => p.pos).getD 0
      let c1 : Option CState := sizes.eraseDups.foldl (fun (c' : Option CState) (n, name) => c'.bind fun c' =>
        if c'.st.proofEnv == s.ctx.env && c'.st.envBinders.any (·.name == 92 :: name) then some c' else
        let b := compileOneWith true envs c' { s with toks := Notation.matrixIndexBinder n name pos }
        match b.outcomesRev.head? with
        | some (.compiled _ _) => some { b with idx := c'.idx, outcomesRev := c'.outcomesRev, proofs := c'.proofs }
        | _ => none) (some c)
      (match c1 with
      | some c1 =>
        let r2 := compileOneWith true envs c1 { s with toks := toks }
        (match r2.outcomesRev.head? with
        | some (.compiled _ _) => r2
        | _ => r)
      | none => r)
    | _, _ => r
  -- (`an $I\times J$ matrix over $R$`, `an $m\times n$ matrix over $R$`: a family of maps from
  -- the columns into `R` indexed by the rows, `Notation.matrixRect`; an index set of a size
  -- is bound before this sentence as above. Only where the sentence is not read otherwise.)
  let scopeOf (k : Codes) : Option BindInfo :=
    ((if c.st.proofEnv == s.ctx.env then c.st.envBinders else []) ++ c.st.fixedAt s.ctx.sec).find? fun (b : BindInfo) => b.name == k
  let isTyName (k : Codes) : Bool := match scopeOf k with
    | some b => (match b.ty with | .kind _ => true | _ => false)
    | none => false
  -- (a letter of a side that the result has in scope is what it was bound as, a type or a
  -- number. Another letter is first a type, which the sentence itself may bind before the
  -- matrix (`Let $I$ be a finite index set and let $A$ be an $I\times I$ matrix over
  -- $\mathbb{R}$.`), and then a size)
  let rect (isTy : Codes → Bool) (r : CState) : CState :=
    match r.outcomesRev.head?, (if s.ctx.kind == EnvKind.text then none else Notation.matrixRects isTy 8 s.toks [] false) with
    | some (.compiled _ _), _ => r
    | some _, some (toks, sizes) =>
      let pos := (s.toks.head?.map fun (p : PTok) => p.pos).getD 0
      let c1 : Option CState := sizes.eraseDups.foldl (fun (c' : Option CState) (n, name) => c'.bind fun c' =>
        if c'.st.proofEnv == s.ctx.env && c'.st.envBinders.any (·.name == 92 :: name) then some c' else
        let b := compileOneWith true envs c' { s with toks := Notation.matrixIndexBinder n name pos }
        match b.outcomesRev.head? with
        | some (.compiled _ _) => some { b with idx := c'.idx, outcomesRev := c'.outcomesRev, proofs := c'.proofs }
        | _ => none) (some c)
      (match c1 with
      | some c1 =>
        let r2 := compileOneWith true envs c1 { s with toks := toks }
        (match r2.outcomesRev.head? with
        | some (.compiled _ _) => r2
        | _ => r)
      | none => r)
    | _, _ => r
  let r := rect isTyName (rect (fun k => isTyName k || (scopeOf k).isNone) r)
  -- (`$G/N$`: the sentence is about a group with a surjective homomorphism from `G` whose
  -- kernel is `N`, which the result binds from here on; of rings in the same way. The
  -- binder is read as a sentence of its own before this one, and leaves no outcome)
  let r := match r.outcomesRev.head? with
    | some (.compiled _ _) => r
    | _ =>
      let pairs := if s.ctx.kind == EnvKind.text then [] else Notation.quotientPairs s.toks
      -- (by a subset that the result has bound as a normal subgroup or an ideal: the
      -- quotient by another subset is no group, and a statement about it would say nothing)
      let inScope : List BindInfo := (if c.st.proofEnv == s.ctx.env then c.st.envBinders else []) ++ c.st.fixedAt s.ctx.sec
      -- (or by a relation that the article defines as an object: the quotient is meaningful
      -- where the relation is an equivalence relation, an obligation of the claim)
      let defined (n : Nat) : Bool := c.st.globs.any fun (gl : Glob) => gl.key == Notation.byName n && !gl.family
      let pairs := if pairs.all (fun (_, n) => Notation.quotientBy c.st.vocab.constQuot inScope n || defined n) then pairs else []
      -- (`$[x]$` in a result with one equivalence relation and no quotient yet: the class of
      -- `x` in the quotient by that relation, which the result binds here)
      let relMaps (c' : CState) : List Codes := (if c'.st.proofEnv == s.ctx.env then c'.st.envBinders else []).filterMap
        fun (b : BindInfo) => if Notation.isRelQuotMap b.name then some b.name else none
      let classes : Bool := Notation.classBrackets (.cmd w!"@c") (s.toks.length + 1) none s.toks != s.toks
      let pairs := if pairs.isEmpty && classes && (relMaps c).isEmpty && s.ctx.kind != EnvKind.text then
          (match Notation.relationPairs c.st.vocab.constQuot inScope (c.st.tyVars.map fun (e : Codes × List Ty) => e.1) with
          | [p] => [p]
          | _ :: _ => []
          -- (or the relation that the article has defined as the symbol `\sim`)
          | [] =>
            let rec last2 : Nat → Ty → Option Nat
              | _, .fn (.tvar k) (.fn (.tvar k') .prop) => if k == k' then some k else none
              | f + 1, .fn _ b => last2 f b
              | _, _ => none
            (match (c.st.globs.filterMap fun (gl : Glob) => match gl.key with
                | 92 :: sym => if gl.family then none else (Notation.symCode sym).map (gl, ·)
                | _ => none).getLast? with
            | some (gl, n) => (match ((last2 16 gl.ty).bind fun k => (c.st.tyVars[k]?).map fun (e : Codes × List Ty) => e.1).bind Notation.tyToks with
              | some g => [(g, n)]
              | none => [])
            | none => []))
        else pairs
      let pos := (s.toks.head?.map fun (p : PTok) => p.pos).getD 0
      let has (c' : CState) (g : List Tok) (n : Nat) (rel : Bool) : Bool :=
        c'.st.proofEnv == s.ctx.env && c'.st.envBinders.any (·.name == 92 :: Notation.quotName true g n rel)
      let c2 := pairs.foldl (fun (c' : CState) (g, n) =>
        if has c' g n false || has c' g n true then c' else
        -- (a group, a commutative ring, or the set of the classes of an equivalence relation)
        let bound (kind : Nat) : Option CState :=
          let b := compileOneWith true envs c' { s with toks := Notation.quotientBinder kind g n pos }
          match b.outcomesRev.head? with
          | some (.compiled _ _) => some { b with idx := c'.idx, outcomesRev := c'.outcomesRev, proofs := c'.proofs }
          | _ => none
        (if Notation.quotientBy c.st.vocab.constQuot inScope n then
          ((bound 0).orElse fun _ => bound 1).orElse fun _ => bound 2
         else bound 3).getD c') c
      let toks := pairs.foldl (fun (ts : List PTok) (g, n) => Notation.quotientNamed g n (has c2 g n true) ts) s.toks
      -- (`$[x]$`: the class of `x`, where the result has one quotient by a relation)
      let toks := match relMaps c2 with
        | [nm] => Notation.classBrackets (.cmd (nm.drop 1)) (toks.length + 1) none toks
        | _ => toks
      if toks == s.toks then r else
      let r2 := compileOneWith true envs c2 { s with toks := toks }
      (match r2.outcomesRev.head? with
      | some (.compiled _ _) => r2
      | _ => r)
  -- (`$f\colon A\to Y$` for a subset `A` of a type that the article binds: the set as a
  -- domain. The result binds, from here on, a type with its inclusion whose values are the
  -- elements of `A`; the map is one of that type, and a letter bound in `A` after it is an
  -- element of it. The binder is read as a sentence of its own, and leaves no outcome.
  -- This reading comes first: a map of the whole type that sends `A` into the codomain
  -- would be said to be injective or surjective on the whole type)
  let r :=
      -- (the reading with the domains, of the tokens `toks` after the state `c0`: none where
      -- no set of the scope stands in a type position)
      let route (c0 : CState) (toks0 : List PTok) : Option CState :=
        -- (the set letters in type positions, each with the letter of the type of its objects)
        let cands : List Codes := domainCands s c0 (if s.ctx.kind == EnvKind.text then [] else Notation.domainLetters toks0)
        if cands.isEmpty then none else
        let pos := (toks0.head?.map fun (p : PTok) => p.pos).getD 0
        let c2 := bindDomains envs s c0 cands pos
        -- (the sets whose domain the result has now: none in a vocabulary without the words)
        let cands := cands.filter (domainBound s c2)
        if cands.isEmpty then none else
        let toks := cands.foldl (fun (ts : List PTok) (g : Codes) => Notation.domainNamed g 0 none ts) toks0
        some (compileOneWith true envs c2 { s with toks := toks })
      -- (`Let $A$ be a subset of $X$ and let $f\colon A\to Y$ be a map.`: the set is bound by
      -- the sentence itself. What stands before the `let` of the map is read first, as a
      -- sentence of its own; then the map, with the domain)
      let r2 : Option CState := (route c s.toks).orElse fun _ =>
        (Notation.splitLetBeforeMap s.toks).bind fun (p1, p2) =>
          let b := compileOneWith true envs c { s with toks := p1 }
          match b.outcomesRev.head? with
          | some (.compiled _ _) => route { b with idx := c.idx, outcomesRev := c.outcomesRev, proofs := c.proofs } p2
          | _ => none
      match r2 with
      | none => r
      | some r2 =>
        (match r2.outcomesRev.head?, r.outcomesRev.head? with
        | some (.compiled _ _), _ => r2
        -- (not read with the domain: its finding. Another reading that binds the map is one
        -- of a map of the whole type, which is another map; it is not taken instead)
        | _, _ =>
          match r2.outcomesRev with
          | .failed ⟨_, msg⟩ :: before =>
            -- (a word that asks for a structure on the domain)
            let has (ws : Codes) : Bool := (List.range (msg.length + 1)).any fun i => ws.isPrefixOf (msg.drop i)
            if has w!"as a domain" && has w!"was bound without it" then
              { r2 with outcomesRev := .failed ⟨E.finding, (msg.takeWhile (· != 58)) ++
                  w!": a subset as the domain or the codomain of a map is read as a domain of its own. It has the topology and the distances of the type around it, and its operations where the result has bound it as a subgroup or a subring of that type; this sentence asks for a structure that it does not have so. Say it of a map of the whole type where that is meant ($f\\colon X\\to Y$)"⟩ :: before }
            else r2
          | _ => r2)
  -- (a noun for a tuple where it binds no tuple: said of a tuple, after `there is`, or
  -- with another number of components than its definition has)
  match r.outcomesRev with
  | .compiled _ _ :: _ => r
  | _ :: before =>
    match Tuples.mentions c.st.tupleNouns (s.toks.length + 1) s.toks with
    | some n =>
      let name : Codes := (n.name.foldl (fun (acc : Codes) w => if acc.isEmpty || w == w!"-" || acc.getLast? == some 45 then acc ++ w else acc ++ [32] ++ w) [])
      let msg : Codes := [34] ++ name ++ w!"\" is a noun of the article for a tuple of " ++ (Nat.toDigits 10 n.comps.length).map Char.toNat ++
        w!" objects. It is read where it binds such a tuple: Let $(X,T)$ be …, For every … $(X,T)$, …; it is not read here"
      { r with outcomesRev := .failed ⟨E.finding, msg⟩ :: before }
    | none =>
      -- (`$G/N$` that is not read as a quotient)
      match if s.ctx.kind == EnvKind.text || c.st.vocab.constQuot.all (·.isEmpty) then none else (Notation.quotientPairs s.toks).head? with
      | some (gt, n) =>
        let inScope : List BindInfo := (if c.st.proofEnv == s.ctx.env then c.st.envBinders else []) ++ c.st.fixedAt s.ctx.sec
        -- (a letter of a type; two numbers are a fraction, which failed for a reason of its own)
        let g : Nat := match gt with | [Tok.mvar g] => g | _ => 0
        if !(inScope.any fun b => b.name == [g] && (match b.ty with | .kind _ => true | _ => false)) then r else
        if Notation.quotientBy c.st.vocab.constQuot inScope n then r else
        if c.st.globs.any (fun (gl : Glob) => gl.key == Notation.byName n && !gl.family) then r else
        let by_ : Codes := Notation.byName n
        let msg : Codes := [36, g, 47] ++ by_ ++ [36] ++ w!" is read as a quotient where a sentence before, in the same result, has bound $" ++ by_ ++
          w!"$ as a normal subgroup of the group $" ++ [g] ++ w!"$, as an ideal of the commutative ring $" ++ [g] ++
          w!"$ or as an equivalence relation on $" ++ [g] ++ w!"$ (Let $" ++ by_ ++ w!"$ be a normal subgroup of $" ++ [g] ++
          w!"$.): the quotient by another subset is no group, and by another relation no set of classes"
        { r with outcomesRev := .failed ⟨E.finding, msg⟩ :: before }
      | none => r
  | [] => r

/-- The notations that a structure named with its symbols gives them (`Let $(G,\star)$ be a
group.`: `$x\star y$` is the product in `G`): for the classes `cls` of the type and the
symbols in their order, by the notation that the first class with as many names is written
with (`TyCon.carried`). A symbol of the vocabulary for that notation (`+`, `\cdot`, `\le`)
stands for itself. None where a symbol does not fit. -/
def tupleMacros (V : Vocab) (k : Nat) (cls : List Ty) (ss : List Tok) : Option (List SymMacro) := do
  let ops ← cls.findSome? fun c => match c.conApp with
    | some (k, _) => ((V.tycon? k).map (·.carried)).bind fun ops => if ops.length == ss.length && !ops.isEmpty then some ops else none
    | none => none
  let l : MT := .id w!"\\@slot0"
  let r : MT := .id w!"\\@slot1"
  let ms ← (ss.zip ops).mapM fun ((t, op) : Tok × OpKey) =>
    let own : Bool := match t, op with
      | .msym 43, .add => true
      | .msym 42, .mul => true
      | .cmd c, .mul => c == w!"cdot"
      | .cmd c, .le => c == w!"le" || c == w!"leq"
      | _, _ => false
    if own then some none else
    match t, op with
    | .cmd c, .mul => if Math.opSyms.contains c then some (some ({ sym := [92] ++ c, left := w!"\\@slot0", right := w!"\\@slot1", body := .mul l r, on := some k } : SymMacro)) else none
    | .cmd c, .add => if Math.opSyms.contains c then some (some { sym := [92] ++ c, left := w!"\\@slot0", right := w!"\\@slot1", body := .add l r, on := some k }) else none
    | .cmd c, .le => if Math.relSyms.contains c then some (some { sym := [92] ++ c, left := w!"\\@slot0", right := w!"\\@slot1", body := .chain l [(.le, r)], on := some k }) else none
    | _, _ => none
  pure (ms.filterMap id)

open Compile in
/-- A sentence, read (`compileOneBody`), also in two forms that define an object by what
is said of it:

* `Define a relation $\sim$ on $X$ by $x\sim y$ if and only if $φ$.`: the relation as an
  object of the article (`Notation.relationDef`), and `Define a binary operation $\star$ on $X$
  by $x\star y=e$.` in the same way (`Notation.operationDef`), and a decoration over a
  variable, `For $x\in X$ let $\bar{x}=e$.` (`Notation.decorDef`), and an operator written
  before the object it is applied to, `For … let $(Tg)(x)=e$.` (`Notation.operatorDef`);
* `Define $g\colon A\to B$ by $φ$ …`: a map with the property `φ`, in a result or a proof.
  The sentence claims that there is such a map (`There is a map $g\colon A\to B$ with
  $φ$ …`): that is the obligation of a definition by a property, such as that a map on the
  classes of a quotient is well defined by its values on representatives. The sentences
  after it are about every map with the property (`Let $g\colon A\to B$ be a map with
  $φ$ …`): no map is chosen, so nothing depends on which one it is. -/
def compileOneCore (envs : List (Codes × Nat)) (c : CState) (s : Sentence) : CState :=
  let r := compileOneBody envs c s
  match r.outcomesRev.head? with
  | some (.compiled _ _) => r
  | _ =>
    -- (`Let $(G,\star)$ be a group.`: the structure, with its notation for the symbols)
    -- (every such structure of the sentence, `Let $(G,\star)$ and $(H,\diamond)$ be groups.`)
    let rec tuples : Nat → List PTok → List (Nat × List Tok) → List PTok × List (Nat × List Tok)
      | 0, ts, acc => (ts, acc)
      | f + 1, ts, acc => match Notation.tupleBinder ts with
        | some (ts', x, ss) => tuples f ts' (acc ++ [(x, ss)])
        | none => (ts, acc)
    let (toks, structs) := tuples 4 s.toks []
    let named : Option CState := if structs.isEmpty then none else
      let r2 := compileOneBody envs c { s with toks := toks }
      match r2.outcomesRev.head? with
      | some (.compiled _ _) =>
        let bound : List BindInfo := r2.st.envBinders ++ r2.st.fixed.map fun (e : Nat × BindInfo) => e.2
        let of (xs : Nat × List Tok) : Option (List SymMacro) :=
          (bound.findSome? fun (b : BindInfo) => match b.ty with
            | .kind k => if b.name == [xs.1] then some k else none
            | _ => none).bind fun k =>
              tupleMacros r2.st.vocab k (((r2.st.tyVars[k]?).map fun (e : Codes × List Ty) => e.2).getD []) xs.2
        (structs.mapM of).map fun (ms : List (List SymMacro)) =>
          { r2 with st := { r2.st with symMacros := r2.st.symMacros ++ ms.flatten } }
      | _ => none
    if let some r2 := named then r2 else
    match (((Notation.relationDef s.toks).orElse fun _ => Notation.operationDef s.toks).orElse fun _ =>
        Notation.decorDef s.toks).orElse fun _ => Notation.operatorDef s.toks with
    | some toks =>
      let r2 := compileOneBody envs c { s with toks := toks }
      (match r2.outcomesRev.head? with
      | some (.compiled _ _) => r2
      | _ => r)
    | none =>
      match (if s.ctx.kind == EnvKind.text then none else Notation.defineBy s.toks) with
      | none => r
      | some (_, exists_, binder) =>
        -- (the claim that there is such a map, under the hypotheses so far; then the map)
        let r1 := compileOneBody envs c { s with toks := exists_ }
        match r1.outcomesRev with
        | .compiled cs1 ds1 :: _ =>
          let r2 := compileOneBody envs { r1 with idx := c.idx, outcomesRev := c.outcomesRev } { s with toks := binder }
          (match r2.outcomesRev with
          | .compiled cs2 ds2 :: _ => { r2 with outcomesRev := .compiled (cs1 ++ cs2) (ds1 ++ ds2) :: c.outcomesRev }
          | _ => r)
        | _ => r

open Compile in
/-- A sentence, read (`compileOneCore`). After a sentence of a result that has a set as the
domain or the codomain of a map in a later sentence (`envTable`), the domain of the set is
bound as soon as the result has bound the set: what the result binds in the set after
that (`Let $a\in A$.`), before the map too, is an element of the domain. -/
def compileOneScoped (envs : List (Codes × Nat)) (c : CState) (s : Sentence) : CState :=
  let r := compileOneCore envs c s
  match s.ctx.kind with
  | .result _ =>
    let gs : List Codes := (envs.filterMap fun ((k, e) : Codes × Nat) => match k with
      | 0 :: g => if e == s.ctx.env then some g else none
      | _ => none).eraseDups
    if gs.isEmpty then r else
    let pos := (s.toks.getLast?.map fun (p : PTok) => p.pos).getD 0
    let pending := (domainCands s r gs).filter fun (g : Codes) => !domainBound s r g
    let whole := bindDomains envs s r pending pos
    -- (a sentence that binds the set and more after it, `Let $A$ be a subset of $X$ and let
    -- $a\in A$.`: its parts one after the other, with the domain bound after the part that
    -- binds the set. Where a part is not read so, the sentence as a whole)
    match (if pending.isEmpty then [] else Notation.splitLets s.toks).reverse with
    | last :: before =>
      let step (st : Option CState) (part : List PTok) : Option CState := st.bind fun (c' : CState) =>
        let b := compileOneCore envs c' { s with toks := part }
        match b.outcomesRev.head? with
        | some (.compiled _ _) =>
          let b := { b with idx := c'.idx, outcomesRev := c'.outcomesRev, proofs := c'.proofs }
          some (bindDomains envs s b (domainCands s b gs) pos)
        | _ => none
      (match before.reverse.foldl step (some c) with
      | some c' =>
        let b := compileOneCore envs c' { s with toks := last }
        (match b.outcomesRev.head? with
        | some (.compiled _ _) => bindDomains envs s b (domainCands s b gs) pos
        | _ => whole)
      | none => whole)
    | [] => whole
  | _ => r

/-- A sentence, read (`compileOneScoped`). A notation that a sentence of a theorem, a lemma
or a proof declares (`We write $x\preceq y$ if $f(x)=f(y)$.`) is a notation of that result
and its proof: its right side may name their variables, and in another result these letters
are other objects. A notation of the running text, of a definition, a remark or an example
is one of the article. -/
def compileOne (envs : List (Codes × Nat)) (c : CState) (s : Sentence) : CState :=
  let c := { c with st := { c.st with sentWords := s.toks.filterMap fun (p : PTok) => match p.tok with
    | .word w => some (Grammar.lower w)
    | _ => none } }
  -- A prose convention is not permission to fall back to Real.log.
  let words := c.st.sentWords
  let base := (words.dropWhile (· != w!"logarithms")).drop 1
  let explicitBase := s.ctx.kind == .text && (match base with
    | verb :: rest =>
      [w!"are", w!"have", w!"use"].contains verb &&
        rest.any (fun w => [w!"binary", w!"decimal", w!"common", w!"base"].contains w)
    | [] => false)
  let r := compileOneScoped envs c s
  let r := { r with logConflict := c.logConflict || explicitBase }
  let ofResult : Bool := match s.ctx.kind with
    | .proof => true
    | .result n => ![w!"definition", w!"remark", w!"example"].contains n
    | .text => false
  let n0 := c.st.templates.length
  let m0 := c.st.symMacros.length
  if !ofResult || (r.st.templates.length ≤ n0 && r.st.symMacros.length ≤ m0) then r else
  { r with st := { r.st with
      templates := r.st.templates.take n0 ++
        (r.st.templates.drop n0).map fun (t : Template) => { t with env := some s.ctx.env },
      symMacros := r.st.symMacros.take m0 ++
        (r.st.symMacros.drop m0).map fun (t : SymMacro) => { t with env := some s.ctx.env } } }

/-- Compile a list of sentences, starting from a compiler state. -/
def compileAll (envs : List (Codes × Nat)) (c : CState) (ss : List Sentence) : CState :=
  ss.foldl (compileOne envs) c

theorem compileAll_append (envs : List (Codes × Nat)) (c : CState) (a b : List Sentence) :
    compileAll envs c (a ++ b) = compileAll envs (compileAll envs c a) b := by
  simp [compileAll, List.foldl_append]

/-- Results whose printed proof compiled completely: the proof is their premise. -/
def closeProofs (ss : List Sentence) (claims : List Claim) (ps : List ProofInfo) : List Claim :=
  claims.map fun cl =>
    match cl.role with
    | .statement env =>
      let label := (ss.find? (fun s => s.ctx.env == env)).map (·.ctx.key) |>.getD []
      match ps.find? (fun p => p.proves == label && p.complete && !p.steps.isEmpty) with
      | some p => { cl with premises := (p.steps ++ p.cites).eraseDups }
      | none => cl
    | _ => cl

def beginDocument (ts : List PTok) : List PTok :=
  match ts.findIdx? (fun t => t.tok == .begin w!"document") with
  | some i => ts.drop (i + 1)
  | none => ts

/-- The document of a compiled article, from the final compiler state. -/
def finish (ss : List Sentence) (c : CState) : Doc :=
  let st := c.st
  let claims := closeProofs ss st.claims c.proofs
  -- (the letters of a claim's variables are those of the article: a letter that the reading
  -- of a sentence made for a noun phrase without one is none)
  let letters : List Codes := (ss.flatMap fun s => s.toks.filterMap fun p => match p.tok with
    | .mvar ch => some [ch]
    | .cmd nm => some (92 :: nm)
    | _ => none).eraseDups
  let base (v : Codes) : Codes := match v with
    | 92 :: rest => 92 :: rest.takeWhile Lex.isLetter
    | ch :: _ => [ch]
    | [] => []
  let claims := claims.map fun cl =>
    if cl.vars.isEmpty then cl else { cl with vars := cl.vars.map fun v => if letters.contains (base v) then v else [] }
  let typedAny : Bool := (Tm.defTyped st.values).any id || claims.any (·.body.typedVia (Tm.defTyped st.values))
  ⟨st.globs, st.values, claims, ss.map (fun s => (s.ctx, s.start, s.stop)), c.outcomesRev.reverse,
    st.labels, c.proofs, st.preds ++ st.named ++ st.ops ++ st.classes ++ st.notions ++
      (st.verbs.map fun e => (e.1, e.2.2)) ++ st.prefixed, st.tyVars,
    -- (no flags for an article without such types: its document is as before; an article
    -- that binds no type but uses an entry of the field `types` without a type, `the common
    -- gcd of $A$`, has its claims stated by the translator too: `readable` has no constants of
    -- the vocabulary's types)
    if st.tyVars.isEmpty && !typedAny then [] else Tm.defTyped st.values,
    if st.tyVars.isEmpty && !typedAny then [] else claims.map (·.body.typedVia (Tm.defTyped st.values)),
    ss.zipIdx.filterMap fun (s, i) => (Grammar.attribution s).map fun a => (i, a.2)⟩

/-- Compile the sentences of an article into its document. -/
def assemble (V : Vocab) (ss : List Sentence) : Doc :=
  finish ss (compileAll (envTable ss) { st := { vocab := V } } ss)

def isBeginDocument (l : Codes) : Bool := l.take 16 == w!"\\begin{document}"

/-- Lex and segment the paragraph blocks in order: the completed sentences, the
final math-mode stack and the segmentation state. -/
def lexSeg (ms : Macros) : List (Nat × List Codes) → List Bool → Segment.St →
    Option (List Sentence × List Bool × Segment.St)
  | [], m, s => some ([], m, s)
  | (p, ls) :: bs, m, s =>
    match lexBlock ms (joinLines ls) m with
    | none => none
    | some (t, m') =>
      let r := segBlock p (t ++ blockBreak m') s
      match lexSeg ms bs m' r.2 with
      | none => none
      | some (rest, m'', s'') => some (r.1 ++ rest, m'', s'')

theorem lexSeg_nil (ms : Macros) (m : List Bool) (s : Segment.St) : lexSeg ms [] m s = some ([], m, s) := rfl

theorem lexSeg_cons (ms : Macros) (p : Nat) (ls : List Codes) (b : Codes) (bs : List (Nat × List Codes))
    (m m' m'' : List Bool) (s s' s'' : Segment.St) (t : List PTok) (ss rest : List Sentence)
    (h0 : joinLines ls = b) (h1 : lexBlock ms b m = some (t, m')) (h2 : segBlock p (t ++ blockBreak m') s = (ss, s'))
    (h3 : lexSeg ms bs m' s' = some (rest, m'', s'')) :
    lexSeg ms ((p, ls) :: bs) m s = some (ss ++ rest, m'', s'') := by
  simp [lexSeg, h0, h1, h2, h3]

/-! ## The standing context of an article

The running text binds letters for the results after it (`Let $G$ be a group.`, to the end
of its section; `Throughout, let …`, to the end of the article). Where one such sentence is
about a letter of another (`Let $V$ be a finite set. Let $P$ be the set of all subsets of
$V$. Let $K$ be a subset of $P$.`), the sentences are a context: every result of their
scope that uses one of the letters begins with all of them, in their order, as if it
stated them itself. The sentences are put there before the article is compiled, each with
its place in the source, so a finding about one names the sentence of the text. -/
namespace Standing

/-- The letters of a formula: its free identifiers and the commands in it. -/
def formulaLetters (ts : List MTok) : List Codes :=
  (match Math.parseFormula ts with
    | some m => Compile.freeIds 64 [] m ++ Compile.subKeys 64 m
    | none => []) ++
  ts.filterMap fun (t : MTok) => match t with | .id n => some n | .cmd n => some (92 :: n) | _ => none

/-- The letters at the start of a formula, before its first sign that is no comma
(`f` in `f\colon V\to V`, `x`, `y` in `x,y\in A`). -/
def leadingLetters : List MTok → List Codes
  | .id n :: .sym 44 :: rest => n :: leadingLetters rest
  | .cmd n :: .sym 44 :: rest => (92 :: n) :: leadingLetters rest
  | .id n :: _ => [n]
  | .cmd n :: _ => [92 :: n]
  | _ => []

def boundLetters (ts : List MTok) : List Codes :=
  let vs := match Grammar.binderMath ts with
    | some (vs, _) => vs
    | none => match Math.parseFormula ts with
      | some (.id n) => [n]
      | some (.conj xs) | some (.tuple xs) => xs.filterMap fun (x : MT) => match x with | .id n => some n | _ => none
      | _ => []
  if vs.isEmpty then leadingLetters ts else vs

def quant : List Codes := [w!"all", w!"every", w!"each", w!"any", w!"some",
  w!"let", w!"fix", w!"choose", w!"pick", w!"take", w!"given", w!"no"]

def preps : List Codes := [w!"of", w!"in", w!"on", w!"from", w!"to", w!"over", w!"with", w!"onto", w!"into", w!"between"]

/-- The letters that a sentence binds itself (after `let`, `for every`, `there is`, …). -/
def boundIn : Nat → List Chunk → Bool → List Codes
  | 0, _, _ => []
  | _ + 1, [], _ => []
  -- (`there is $x$`, `there are $x,y$`: `is` and `are` bind after `there` only)
  | f + 1, .w t :: .w w :: rest, q =>
    if t == w!"there" && (w == w!"is" || w == w!"are" || w == w!"exists" || w == w!"exist") then boundIn f rest true
    else if preps.contains t then boundIn f (.w w :: rest) false
    else boundIn f (.w w :: rest) (q || quant.contains t)
  | f + 1, .w w :: rest, q =>
    -- (a formula after a preposition is what the bound object is about: `all subsets of $V$`)
    if preps.contains w then boundIn f rest false else boundIn f rest (q || quant.contains w)
  | f + 1, .m ts :: rest, q => (if q then boundLetters ts else []) ++ boundIn f rest false
  | f + 1, _ :: rest, _ => boundIn f rest false

/-- The letters that a sentence binds, and the other letters in it. -/
def info (toks : List PTok) : List Codes × List Codes :=
  match Grammar.chunks (toks.length + 1) toks [] with
  | none => ([], [])
  | some cs =>
    let b := (boundIn (cs.length + 1) cs false).eraseDups
    let m := (cs.flatMap fun (c : Chunk) => match c with
      | .m ts => formulaLetters ts
      | .d ts _ => formulaLetters ts
      | _ => []).eraseDups
    (b, m.filter fun n => !b.contains n)

/-- The letters at the start of the formulas of `ts`. -/
def headLetters (ts : List PTok) : List Codes :=
  match Grammar.chunks (ts.length + 1) ts [] with
  | some cs => cs.flatMap fun (c : Chunk) => match c with | .m ms => leadingLetters ms | _ => []
  | none => []

/-- `Here $S$ denotes the set of …`, `Here, $\varphi$ denotes Euler's totient function.`,
`Here $m\coloneqq e$ and $g\coloneqq e'$.`: in the statement of a result, a definition written
after the claim that uses it. The sentence as a definition (`Let $S$ denote …`, `Set …`),
and the letters it defines. Not `Here $C$ denotes a constant …`: what follows `denotes` is
`the`, a formula or a name with a capital letter. -/
def hereDef (toks : List PTok) : Option (List PTok × List Codes) := do
  let h ← toks.head?
  if !Flex.isW h w!"here" then none
  let rest := match toks.drop 1 with
    | c :: r => if Flex.isP c 44 then r else c :: r
    | [] => []
  let pos := h.pos
  let mo : PTok := ⟨.mopen, pos, true⟩
  let mc : PTok := ⟨.mclose, pos, true⟩
  -- (only formulas that define, joined by `and` and commas)
  let defining : Option (List PTok × List Codes) :=
    if (Flex.segs rest).all (fun (m, ts) =>
        if m then Flex.hasDef ts else ts.all fun p => Flex.isW p w!"and" || Flex.isP p 44 || Flex.isP p 46)
    then some (Flex.W pos w!"Set" :: rest, headLetters rest) else none
  let (x, r1) ← Flex.mathAt rest
  match r1 with
  | d :: n :: more =>
    if Flex.isWs d [w!"denotes", w!"denote"] then
      let ok := Flex.isW n w!"the" || n.tok == .mopen ||
        (match n.tok with | .word (c :: _) => !n.math && 65 ≤ c && c ≤ 90 | _ => false)
      if !ok then none
      some ([Flex.W pos w!"Let", mo] ++ x ++ [mc, { d with tok := .word w!"denote" }, n] ++ more,
        headLetters ([mo] ++ x ++ [mc]))
    else defining
  | _ => defining

/-- The sentences with each definition `Here …` of a statement (`hereDef`) as a definition,
before the first sentence of the statement that uses a letter it defines; it stays in its
place if that sentence binds a letter that the definition uses or defines. -/
def hereFirst (ss : List Sentence) : List Sentence :=
  if !ss.any (fun s => Flex.inStatement s && (hereDef s.toks).isSome) then ss else
  ss.foldl (fun (acc : List Sentence) s =>
    if !Flex.inStatement s then acc ++ [s] else
    match hereDef s.toks with
    | none => acc ++ [s]
    | some (toks', defd) =>
      let s' := { s with toks := toks' }
      let uses := (info toks').2.filter fun n => !defd.contains n
      let j := acc.findIdx fun t => t.ctx.env == s.ctx.env &&
        (let (b, m) := info t.toks; (b ++ m).any defd.contains)
      match acc[j]? with
      | none => acc ++ [s']
      | some t =>
        if (info t.toks).1.any (fun n => uses.contains n || defd.contains n) then acc ++ [s']
        else acc.take j ++ [s'] ++ acc.drop j) []

/-- A sentence of the running text that binds letters for the results after it: whether it
holds to the end of the article, and the sentence as a result states it (`Let …`). -/
def standing (toks : List PTok) : Option (Bool × List PTok) :=
  let isLet (t : PTok) : Bool := match t.tok with
    | .word w => Grammar.lower w == w!"let" || Grammar.lower w == w!"fix"
    | _ => false
  let i := toks.findIdx isLet
  if i ≥ toks.length || i > 7 then none else
  let pre := toks.take i
  if !(pre.all fun t => match t.tok with | .word _ | .punct 44 => true | _ => false) then none else
  let ws : List Codes := pre.filterMap fun t => match t.tok with | .word w => some (Grammar.lower w) | _ => none
  let wide : Option Bool :=
    if ws.isEmpty || ws == [w!"we"] then some false
    else if ws.contains w!"section" || ws.contains w!"subsection" then (if ws.contains w!"subsection" then none else some false)
    else if [w!"throughout", w!"henceforth"].contains (ws.headD []) || ws.take 2 == [w!"in", w!"this"] ||
      ws.take 3 == [w!"from", w!"now", w!"on"] || ws.take 3 == [w!"in", w!"the", w!"sequel"] ||
      ws.take 3 == [w!"in", w!"what", w!"follows"] || ws.take 3 == [w!"for", w!"the", w!"rest"] then some true
    else none
  match wide, toks.drop i with
  | some w, t :: rest =>
    let cap : Tok := match t.tok with
      | .word (c :: cs) => .word ((if 97 ≤ c && c ≤ 122 then c - 32 else c) :: cs)
      | x => x
    some (w, { t with tok := cap } :: rest)
  | _, _ => none

/-- The labels of the assumptions that a sentence of a result makes by their names, and what else
it says: `Under Assumption~\ref{a}, CLAIM`, `CLAIM under Assumption~\ref{a}.`, `Suppose that
Assumptions~\ref{a} and~\ref{b} hold.`, `Assume Assumption~\ref{a} and that CONDITION.` -/
def byName (labels : List Codes) (toks : List PTok) : Option (List Codes × List PTok) :=
  let body := Flex.sentenceBody toks
  let isRef (p : PTok) : Option Codes := match p.tok with
    | .ref k l => if (k == .ref || k == .eqref) && labels.contains l then some l else none
    | _ => none
  -- `the assumptions~\ref{a}, \ref{b} and~\ref{c}`
  let rec refs : Nat → List Codes → List PTok → List Codes × List PTok
    | 0, acc, ts => (acc.reverse, ts)
    | f + 1, acc, ts =>
      let skip := ts.takeWhile fun p => Flex.isP p 44 || Flex.isWs p [w!"and", w!"assumption", w!"assumptions", w!"the"]
      match ts.drop skip.length with
      | r :: more => (match isRef r with
          | some l => refs f (l :: acc) more
          | none => (acc.reverse, ts))
      | [] => (acc.reverse, ts)
  let names (ts : List PTok) : Option (List Codes × List PTok) :=
    match refs (ts.length + 1) [] ts with
    | ([], _) => none
    | r => if ts.head?.any (Flex.isP · 44) then none else some r
  let pos := (toks.head?.map (·.pos)).getD 0
  let stop (ts : List PTok) : List PTok := if ts.isEmpty || Flex.closesDisplay ts then ts else ts ++ [Flex.period pos]
  let under : Option (List Codes × List PTok) := do
    let r ← Flex.afterAny [[w!"under"]] ((toks.take 1).filterMap fun p => match p.tok with | .word w => some (Grammar.lower w) | _ => none)
    if !r.isEmpty then none
    let (ls, rest) ← names (body.drop 1)
    match rest with
    | c :: more => if more.isEmpty then none else some (ls, stop (if Flex.isP c 44 then more else rest))
    | [] => none
  let suppose : Option (List Codes × List PTok) := do
    let t ← body.head?
    if !Flex.isWs t [w!"suppose", w!"assume", w!"let"] then none
    let r := match body.drop 1 with | a :: r => if Flex.isW a w!"that" then r else a :: r | [] => []
    let (ls, rest) ← names r
    let (held, rest) := match rest with
      | h :: more => if Flex.isWs h [w!"holds", w!"hold"] then (true, more) else (false, rest)
      | [] => (false, [])
    if Flex.isW t w!"let" && !held then none
    match rest with
    | [] => some (ls, [])
    | a :: more =>
      if !Flex.isW a w!"and" || more.isEmpty then none else
      some (ls, stop ({ t with tok := .word w!"Suppose" } :: (if more.head?.any (Flex.isW · w!"that") then more else Flex.W pos w!"that" :: more)))
  let trailing : Option (List Codes × List PTok) := do
    let i := body.findIdx (Flex.isW · w!"under")
    if i == 0 || i ≥ body.length then none
    let (ls, []) ← names (body.drop (i + 1)) | none
    some (ls, stop (body.take i))
  under <|> suppose <|> trailing

/-- A sentence of an assumption as a hypothesis: `Let …` and `Suppose …` as they are, a statement
after `Suppose that`. -/
def asHypothesis (toks : List PTok) : List PTok :=
  match toks with
  | t :: rest =>
    if Flex.isWs t [w!"let", w!"suppose", w!"assume", w!"fix"] then toks else
    let t' := match t.tok with
      -- (a word with a capital letter alone starts the sentence)
      | .word (c :: cs) => { t with tok := .word (Lex.lower c :: cs) }
      | _ => t
    Flex.W t.pos w!"Suppose" :: Flex.W t.pos w!"that" :: t' :: rest
  | [] => []

/-- The sentences with the assumptions that a result makes by name stated in the result: a copy of
each sentence of the assumption, before what else the sentence says. An assumption that a
result has stated already is not stated again. Only an assumption that comes before the
result, all of whose sentences are copied. In the running text a condition of such an
assumption asserts nothing: only the sentences that bind its letters stay there. -/
def assumed (ss : List Sentence) : List Sentence :=
  let mine := ss.filter fun s => s.ctx.kind == .text && !s.ctx.label.isEmpty
  if mine.isEmpty then ss else
  let (out, _, made) := ss.foldl (fun (acc : List Sentence × List Codes × List (Nat × Codes)) s =>
    let (out, seen, made) := acc
    if s.ctx.kind == .text then
      (out ++ [s], if s.ctx.label.isEmpty || seen.contains s.ctx.label then seen else s.ctx.label :: seen, made)
    else if !Flex.inStatement s then (out ++ [s], seen, made) else
    match byName seen s.toks with
    | none => (out ++ [s], seen, made)
    | some (ls, rest) =>
      let new := ls.eraseDups.filter fun l => !made.contains (s.ctx.env, l)
      let copies := new.flatMap fun l => (mine.filter (·.ctx.label == l)).map fun a =>
        { ctx := { s.ctx with standing := true }, toks := asHypothesis a.toks, start := a.start, stop := a.stop }
      (out ++ copies ++ (if rest.isEmpty then [] else [{ s with toks := rest }]), seen, made ++ new.map (s.ctx.env, ·)))
    ([], [], [])
  let named := made.map (·.2)
  out.filter fun s => !(s.ctx.kind == .text && named.contains s.ctx.label && !s.ctx.label.isEmpty) ||
    s.toks.head?.any (Flex.isWs · [w!"let", w!"fix"])

structure Entry where
  idx : Nat
  sec : Nat
  wide : Bool
  toks : List PTok
  bound : List Codes
  mentions : List Codes
  start : Nat
  stop : Nat

/-- The sentences of an article with its standing context stated in the results (and the
definitions `Here …` of a statement before the sentences that use them, `hereFirst`). -/
def expand (ss0 : List Sentence) : List Sentence :=
  let ss := hereFirst (assumed ss0)
  let st : List Entry := ss.zipIdx.filterMap fun (s, i) =>
    if s.ctx.kind != .text then none else
    match standing s.toks with
    | some (w, c) =>
      let (b, m) := info c
      if b.isEmpty then none else some ⟨i, s.ctx.sec, w, c, b, m, s.start, s.stop⟩
    | none => none
  if st.isEmpty then ss else
  let dependsOn (x y : Entry) : Bool := y.idx < x.idx && x.mentions.any fun n => y.bound.contains n
  let dependent := st.filter fun x => st.any fun y => dependsOn x y
  if dependent.isEmpty then ss else
  let step (fam : List Nat) : List Nat :=
    fam ++ ((st.filter fun y => !fam.contains y.idx && st.any fun x => fam.contains x.idx && dependsOn x y).map (·.idx))
  let fam := st.foldl (fun f _ => step f) (dependent.map (·.idx))
  let famS := st.filter fun x => fam.contains x.idx
  let infos : List (List Codes × List Codes) := ss.map fun s => match s.ctx.kind with
    | .text => ([], [])
    | _ => info s.toks
  -- the results: the environment, its first sentence, and what it and its proof bind and use
  let firsts : List (Nat × Sentence) := ss.zipIdx.foldl (fun (acc : List (Nat × Sentence)) (s, i) =>
    match s.ctx.kind with
    | .result _ => if acc.any (·.2.ctx.env == s.ctx.env) then acc else acc ++ [(i, s)]
    | _ => acc) []
  let copiesOf (i : Nat) (s0 : Sentence) : List Sentence :=
    let mine : List (List Codes × List Codes) := (ss.zip infos).filterMap fun (s, inf) =>
      match s.ctx.kind with
      | .result _ => if s.ctx.env == s0.ctx.env then some inf else none
      | .proof => if s.ctx.proves == s0.ctx.key then some inf else none
      | .text => none
    let own := (mine.flatMap (·.1)).eraseDups
    let uses := ((mine.flatMap (·.2)).eraseDups).filter fun n => !own.contains n
    let inForce := famS.filter fun x => x.idx < i && (x.wide || x.sec == s0.ctx.sec)
    if !(inForce.any fun x => x.bound.any fun n => uses.contains n) then [] else
    (inForce.filter fun x => !(x.bound.all fun n => own.contains n)).map fun x =>
      { ctx := { s0.ctx with standing := true }, toks := x.toks, start := x.start, stop := x.stop }
  let copies : List (Nat × List Sentence) := firsts.map fun (i, s0) => (i, copiesOf i s0)
  let copied : List Nat := (copies.flatMap fun (_, cs) => cs.map (·.start)).eraseDups
  let gone (i : Nat) : Bool := dependent.any fun x => x.idx == i && copied.contains x.start
  ss.zipIdx.flatMap fun (s, i) =>
    ((copies.lookup i).getD []) ++ (if gone i then [] else [s])

end Standing

/-- The complete compilation of an article from its source lines, with the
vocabulary `V`: the preamble supplies the macros, the paragraphs after
`\begin{document}` the sentences. -/
def compileArticle (V : Vocab) (src : Source) : Option Doc := do
  let k ← src.findIdx? isBeginDocument
  let ms ← macrosOf (joinLines (src.take k))
  let bs := bodyBlocks (src.drop (k + 1)) (linesOffset (src.take (k + 1)))
  let (ss, _, s) ← lexSeg ms bs [] {}
  some (assemble V (Standing.expand (ss ++ segFinish s)))

/-! ## The article's own notions

A definition that is not read still says that there is such a notion. `A metric space is
\emph{homogeneous} if its isometry group acts transitively on points.` makes `homogeneous`
an adjective of metric spaces, and `A \emph{Kripke frame} is an ordered pair …` makes
`Kripke frame` a noun, each without a meaning in Lean: what the article states about them
is read, and holds for whatever the definition means (as for the notions that the preamble
declares, `Declared`). -/

namespace DefinedTerms

def lowerC (c : Nat) : Nat := if 65 ≤ c && c ≤ 90 then c + 32 else c
def letterC (c : Nat) : Bool := (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90)

/-- The words of a text, lower-cased, for the shape of a sentence: a formula `$…$` is the
word `$`, a hyphen between letters the word `-`; commands and other signs are left out. -/
def wordsOfText : Nat → Codes → List Codes → List Codes
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | f + 1, c :: cs, acc =>
    if c == 36 then
      let r := cs.dropWhile (· != 36)
      wordsOfText f (r.drop 1) ([36] :: acc)
    else if c == 92 then wordsOfText f (cs.dropWhile letterC) acc
    else if letterC c then
      let w := (c :: cs).takeWhile letterC
      wordsOfText f ((c :: cs).drop w.length) (w.map lowerC :: acc)
    else if c == 45 && (acc.head?.any fun w => w != [36] && w != [45]) && (cs.head?.any letterC) then
      wordsOfText f cs ([45] :: acc)
    else wordsOfText f cs acc

/-- The text of a group `{…}` after its opening brace, and what follows it. -/
def group : Nat → Nat → Codes → Codes → Option (Codes × Codes)
  | 0, _, _, _ => none
  | _ + 1, _, [], _ => none
  | f + 1, d, c :: cs, acc =>
    if c == 125 && d == 0 then some (acc.reverse, cs)
    else group f (if c == 123 then d + 1 else if c == 125 then d - 1 else d) cs (c :: acc)

def emphCmds : List Codes := [w!"emph", w!"textit", w!"textbf", w!"term", w!"textsl", w!"defn", w!"textsf", w!"df"]
def emphOld : List Codes := [w!"em", w!"it", w!"bf", w!"sl"]

/-- `\textbf{saturated subalgebra}` as `saturated subalgebra` (emphasis inside emphasis). -/
def unwrap (t : Codes) : Codes :=
  match t.dropWhile (· == 32) with
  | 92 :: cs =>
    let name := cs.takeWhile letterC
    match cs.drop name.length with
    | 123 :: r =>
      if emphCmds.contains name then
        match group (r.length + 1) 0 r [] with
        | some (inner, rest) => if rest.all (· == 32) then inner else t
        | none => t
      else t
    | _ => t
  | _ => t

/-- The emphasized phrases of a text, each with the text before it and the text after it. -/
def emphasized : Nat → Codes → Codes → List (Codes × Codes × Codes) → List (Codes × Codes × Codes)
  | 0, _, _, acc => acc.reverse
  | _ + 1, [], _, acc => acc.reverse
  | f + 1, c :: cs, before, acc =>
    let hit : Option (Codes × Codes) :=
      if c == 92 then
        let name := cs.takeWhile letterC
        match cs.drop name.length with
        | 123 :: r => if emphCmds.contains name then group (r.length + 1) 0 r [] else none
        | _ => none
      else if c == 123 then
        match cs with
        | 92 :: r =>
          let name := r.takeWhile letterC
          if emphOld.contains name then group (r.length + 1) 0 (r.drop name.length) [] else none
        | _ => none
      else none
    match hit with
    | some (inner, rest) =>
      -- (`\emph{\textbf{saturated subalgebra}}`: the inner text)
      let inner := unwrap inner
      emphasized f rest (inner.reverse ++ before) ((inner, before.reverse, rest) :: acc)
    | none => emphasized f cs (c :: before) acc

/-- The text without its `\index[…]{…}` entries. -/
def dropIndex : Nat → Codes → Codes
  | 0, cs => cs
  | _, [] => []
  | f + 1, c :: cs =>
    if c == 92 && cs.take 5 == w!"index" && !((cs.drop 5).head?.any letterC) then
      let r := cs.drop 5
      let r := match r with
        | 91 :: r' => (r'.dropWhile (· != 93)).drop 1
        | _ => r
      match r with
      | 123 :: r' => match group (r'.length + 1) 0 r' [] with
        | some (_, rest) => dropIndex f rest
        | none => c :: dropIndex f cs
      | _ => c :: dropIndex f cs
    else c :: dropIndex f cs

/-- The words of a name: letters, with hyphens between them; at most five words. -/
def nameWords (t : Codes) : Option (List Codes) :=
  if t.any (fun c => !(letterC c || c == 32 || c == 45 || c == 10)) then none else
  let ws := wordsOfText (t.length + 1) t []
  let n := (ws.filter (· != [45])).length
  if n == 0 || n > 5 || ws.head? == some [45] || ws.getLast? == some [45] then none else some ws

/-- The first noun of the vocabulary among the words (the earliest, the longest there), in
the singular or the plural. -/
def firstNoun (V : Vocab) (ws : List Codes) : Option Noun :=
  let nouns := V.nouns.filter fun n => !n.sing.isEmpty && n.sing.all fun i => match i with | .w _ => true | _ => false
  (List.range ws.length).findSome? fun i =>
    let here := nouns.filter fun n =>
      let fits (p : Phrase) : Bool := !p.isEmpty && (ws.drop i).take p.length == p.filterMap fun it => match it with | .w w => some w | _ => none
      fits n.sing || fits n.plural
    here.foldl (fun (best : Option Noun) n => match best with
      | some b => if n.sing.length > b.sing.length then some n else some b
      | none => some n) none

def singWords (n : Noun) : List Codes := n.sing.filterMap fun it => match it with | .w w => some w | _ => none

/-- What an emphasized phrase of a definition declares, by the words around it:
`… NOUN … is [called|said to be] \emph{ADJ}`: an adjective of the noun; `a|an \emph{NAME}`:
a noun, of the objects of the noun that the sentence says it is (`is a|an … NOUN`, or the
noun before `is called a`), or else of objects of its own. -/
def declaredBy (V : Vocab) (before name after : Codes) (sure : Bool := true) : Option Declared := do
  let ws ← nameWords name
  -- (in the running text, without a verb that names: only `… is \emph{NAME} if …` and `A
  -- \emph{NAME} is …`)
  let aw0 := wordsOfText (after.length + 1) after []
  if !sure && !(aw0.head?.any fun w => [w!"if", w!"when", w!"whenever", w!"provided", w!"iff", w!"is", w!"consists"].contains w) then none
  -- (a name, not a phrase that goes on: `bisimulation between`)
  if (ws.getLast?.any fun w => [w!"between", w!"of", w!"in", w!"on", w!"for", w!"to", w!"with", w!"and", w!"or", w!"the", w!"a", w!"an", w!"is", w!"if", w!"arbitrary"].contains w) then none
  let bw := wordsOfText (before.length + 1) before []
  let aw := wordsOfText (after.length + 1) after []
  let ends (xs : List Codes) : Bool := bw.reverse.take xs.length == xs.reverse
  let ph (xs : List Codes) : Phrase := xs.map PItem.w
  if ends [w!"a"] || ends [w!"an"] then
    -- a noun
    if V.nouns.any (fun n => n.sing == ph ws) then none else
    -- (`… is called a NAME`: the objects of the noun before; `A NAME is a|an … NOUN`: after)
    let called := bw.contains w!"called" || bw.contains w!"call"
    let base : Option Noun := if called then firstNoun V bw else
      match aw with
      | i :: a :: rest => if (i == w!"is" || i == w!"consists") && (a == w!"a" || a == w!"an") then firstNoun V (rest.take 6) else none
      | _ => none
    -- (a name that ends with a noun is an adjective of that noun, as a declared one)
    let endsNoun := (List.range ws.length).drop 1 |>.any fun p => V.nouns.any fun n => n.sing == ph (ws.drop p)
    if endsNoun then some { words := ws }
    else match base with
      | some n => some { words := ws, base := singWords n }
      | none =>
        -- (a kind of object of its own: where the sentence names it, `is called a NAME`, or
        -- says what it is, `A NAME is …`)
        let says := match aw with
          | i :: _ => i == w!"is" || i == w!"consists" || i == w!"means"
          | [] => false
        if called || says then some { words := ws } else none
  else if ends [w!"is"] || ends [w!"is", w!"called"] || ends [w!"said", w!"to", w!"be"] || ends [w!"are"] ||
      ends [w!"are", w!"called"] || ends [w!"be"] ||
      -- (`We call a metric space $X$ \emph{homogeneous} if …`)
      (ends [[36]] && (bw.contains w!"call" || bw.contains w!"called")) then
    -- an adjective, of the first noun of the sentence
    let n ← firstNoun V bw
    let words := ws ++ singWords n
    if V.mods.any (fun m => m.phrase == ph ws && m.ty == n.ty) then none else some { words }
  else none

end DefinedTerms

/-- The sentences of an article. -/
def sentencesOf (src : Source) : Option (List Sentence) := do
  let k ← src.findIdx? isBeginDocument
  let ms ← macrosOf (joinLines (src.take k))
  let bs := bodyBlocks (src.drop (k + 1)) (linesOffset (src.take (k + 1)))
  let (ss, _, s) ← lexSeg ms bs [] {}
  some (Standing.expand (ss ++ segFinish s))

namespace DefinedTerms

/-- The noun of the vocabulary that the words end with (the longest), or else the first
among them. -/
def headNoun (V : Vocab) (ws : List Codes) : Option Noun :=
  let nouns := V.nouns.filter fun n => !n.sing.isEmpty && n.sing.all fun i => match i with | .w _ => true | _ => false
  let fits (p : Phrase) : Bool :=
    let pw := p.filterMap fun it => match it with | .w w => some w | _ => none
    !pw.isEmpty && pw.length ≤ ws.length && ws.drop (ws.length - pw.length) == pw
  let ending := nouns.filter fun n => fits n.sing || fits n.plural
  match ending.foldl (fun (best : Option Noun) n => match best with
      | some b => if n.sing.length > b.sing.length then some n else some b
      | none => some n) none with
  | some n => some n
  | none => firstNoun V ws

/-- The name of an adjective without the noun it is of, where the sentence repeats it (`are
called left weakly Gorenstein algebras`). -/
def withoutNoun (name noun : List Codes) : List Codes :=
  let k := noun.length
  if k == 0 || name.length ≤ k then name else
  let tail := name.drop (name.length - k)
  let plural := noun.dropLast ++ (noun.getLast?.map (· ++ [115])).toList
  if tail == noun || tail == plural then name.take (name.length - k) else name

/-- The noun of the vocabulary that the words end with (the longest). -/
def headNounEnd (V : Vocab) (ws : List Codes) : Option Noun :=
  let nouns := V.nouns.filter fun n => !n.sing.isEmpty && n.sing.all fun i => match i with | .w _ => true | _ => false
  let fits (p : Phrase) : Bool :=
    let pw := p.filterMap fun it => match it with | .w w => some w | _ => none
    !pw.isEmpty && pw.length ≤ ws.length && ws.drop (ws.length - pw.length) == pw
  (nouns.filter fun n => fits n.sing || fits n.plural).foldl (fun (best : Option Noun) n => match best with
      | some b => if n.sing.length > b.sing.length then some n else some b
      | none => some n) none

/-- What a sentence in one of the forms of a definition declares (`Grammar.DefForm`): an
adjective of the noun of its subject, or a noun, of the objects of that noun or (after a
verb that names) of objects of its own. -/
def declaredByForm (V : Vocab) (named : Bool) (f : Grammar.DefForm) : Option Declared := do
  let (name, _, rest) ← Grammar.nameAbbr f.name
  if !rest.isEmpty then none
  let n := (name.filter (· != w!"-")).length
  if n == 0 || n > 5 || name.head? == some w!"-" || name.getLast? == some w!"-" then none
  if name.any (fun w => w.length < 2 && w != w!"-") then none
  let ph (xs : List Codes) : Phrase := xs.map PItem.w
  let sw := f.subj.filterMap fun c => match c with | Chunk.w w => some w | _ => none
  let genus := headNoun V sw
  if f.noun then
    if V.nouns.any (fun k => k.sing == ph name) then none else
    let endsNoun := (List.range name.length).drop 1 |>.any fun p => V.nouns.any fun k => k.sing == ph (name.drop p)
    if endsNoun then some { words := name }
    else match genus with
      | some g => some { words := name, base := singWords g }
      | none => if named then some { words := name } else none
  else
    let g ← genus
    let name := withoutNoun name (singWords g)
    if name.isEmpty || V.mods.any (fun m => m.phrase == ph name && m.ty == g.ty) then none
    else some { words := name ++ singWords g }

/-- What a sentence that names a notion declares (`Grammar.DefForm.Shape`): the notion, as
an adjective of the noun of its subject or as a noun; and, where the subject introduces an
object of a kind that no field knows (`A geodesic space $X$ is called …`), that kind: its
last word as a noun, the words before it as an adjective of it. -/
def declaredByShape (V : Vocab) (sh : Grammar.DefForm.Shape) : List Declared :=
  let ph (xs : List Codes) : Phrase := xs.map PItem.w
  if sh.name.any (fun w => w.length < 2 && w != w!"-") then [] else
  let genusW := sh.genus.filter (· != w!"-")
  let known : Option Noun := if genusW.isEmpty then none else headNounEnd V genusW
  let isNoun (ws : List Codes) : Bool := V.nouns.any fun k => k.sing == ph ws
  let endsNoun (ws : List Codes) : Bool := (List.range ws.length).drop 1 |>.any fun p => isNoun (ws.drop p)
  match known with
  | some g =>
    if sh.noun then
      if isNoun sh.name then [] else
      if endsNoun sh.name then [{ words := sh.name }] else [{ words := sh.name, base := singWords g }]
    else
      let name := withoutNoun sh.name (singWords g)
      if name.isEmpty || V.mods.any (fun m => m.phrase == ph name && m.ty == g.ty) then []
      else [{ words := name ++ singWords g }]
  | none =>
    -- a kind of object of the article's own: only where the sentence introduces one, in
    -- plain words
    let plain := genusW.all fun w => w.length ≥ 3 && w.all fun c => 97 ≤ c && c ≤ 122
    -- (not a noun of a field that takes a complement, `subset of $A$`)
    let taken := V.nouns.any fun k => k.sing.head? == (genusW.getLast?.map PItem.w) && k.sing.any fun i => match i with | .w _ => false | _ => true
    -- (words for what a sentence speaks of, not for a kind of object)
    let noKind := [w!"theorem", w!"lemma", w!"result", w!"case", w!"condition", w!"property", w!"notion", w!"definition",
      w!"latter", w!"former", w!"above", w!"number", w!"following", w!"object", w!"thing", w!"one", w!"example",
      w!"statement", w!"fact", w!"problem", w!"question", w!"paper", w!"section", w!"proof"].contains (genusW.getLast?.getD [])
    -- (not a noun of the field of types either, `A subset $A$ of $X$ is called …`, `A
    -- topological space $X$ is called …`: where such a definition is not read, the noun
    -- stays the vocabulary's, and the sentences that use it are read as before)
    let ofTypes := (V.generic.kinds ++ V.generic.nouns).any fun k =>
      let pw := k.sing.filterMap fun it => match it with | .w w => some w | _ => none
      !pw.isEmpty && pw.length ≤ genusW.length && genusW.drop (genusW.length - pw.length) == pw
    if genusW.isEmpty || !sh.indefinite || !plain || genusW.length > 3 || taken || noKind || ofTypes then
      -- (without a kind: the name of a kind of object of its own)
      if sh.noun && !isNoun sh.name && sh.genus.isEmpty then [{ words := sh.name }] else []
    else
      let head := genusW.getLast?.getD []
      let kind : List Declared := [{ words := [head] }] ++ (if genusW.length > 1 then [{ words := sh.genus }] else [])
      if sh.noun then
        if sh.name.getLast? == some head then kind ++ [{ words := sh.name }]
        else kind ++ [{ words := sh.name, base := [head] }]
      else
        let name := withoutNoun sh.name [head]
        if name.isEmpty then kind else kind ++ [{ words := name ++ [head] }]

end DefinedTerms

/-- The notions that the article defines in sentences that are not read (definitions, and
sentences of the text), with the vocabulary `V`: to be declared (`Vocab.declare`), so that
the article is read with them. A sentence in one of the forms of a definition declares the
notion it names; any other, the phrases it emphasizes. -/
def definedTerms (V : Vocab) (src : Source) : List Declared :=
  match sentencesOf src with
  | none => []
  | some ss =>
    let d := assemble V ss
    let all := joinLines src
    let unread := (ss.zip d.outcomes).filter fun (s, o) =>
      (match o with | .compiled _ _ => false | _ => true) &&
      (match s.ctx.kind with
        | .result e => e.take 3 == w!"def"
        | .text => true
        | .proof => false)
    -- (declared one after another: a later name may end with an earlier noun)
    let add (acc : Vocab × List Declared) (dcl : Declared) : Vocab × List Declared :=
      let W := acc.1.declareOne dcl
      if W == acc.1 then acc else (W, acc.2 ++ [dcl])
    let (_, ds) := unread.foldl (fun (acc : Vocab × List Declared) (s, _) =>
      let inDef := match s.ctx.kind with | .result e => e.take 3 == w!"def" | _ => false
      let forms : List Grammar.DefForm := match Grammar.chunks (s.toks.length + 1) s.toks [] with
        | some cs => Grammar.DefForm.forms inDef cs
        | none => []
      -- (a verb that names: `is called`, `we say`, `we call`, `is said to be`, `we mean`)
      let named : Bool := s.toks.any fun p => !p.math && (match p.tok with
        | .word w => [w!"called", w!"call", w!"say", w!"said", w!"termed", w!"mean", w!"define"].contains (Grammar.lower w)
        | _ => false)
      let acc1 := match forms.findSome? (fun f => DefinedTerms.declaredByForm acc.1 named f) with
        | some dcl => add acc dcl
        | none => acc
      (
        let shapes : List Grammar.DefForm.Shape := match Grammar.chunks (s.toks.length + 1) s.toks [] with
          | some cs => Grammar.DefForm.shapes cs
          | none => []
        let acc' := shapes.foldl (fun (a : Vocab × List Declared) sh => (DefinedTerms.declaredByShape a.1 sh).foldl add a) acc1
        -- (a sentence that names in one of these shapes: its emphasized phrases say no more)
        if acc'.2.length != acc.2.length || shapes.any (!·.genus.isEmpty) then acc' else
          -- (the phrases that it emphasizes)
          let text := (all.drop s.start).take (s.stop + 1 - s.start)
          let text := DefinedTerms.dropIndex (text.length + 1) text
          (DefinedTerms.emphasized (text.length + 1) text [] []).foldl (fun (acc : Vocab × List Declared) (name, before, after) =>
            match DefinedTerms.declaredBy acc.1 before name after (inDef || named) with
            | some dcl => add acc dcl
            | none => acc) acc)) (V, [])
    ds

/-- The vocabulary an article is read with: `V`, the notions of its preamble (`extra`: and
of the command line), the negations it uses, and the notions that it defines in sentences
that are not read. -/
def Vocab.forArticleRead (V : Vocab) (src : Source) (extra : List Declared := []) : Vocab :=
  let V := (V.forArticle src).declare extra
  V.declare (definedTerms V src)

/-- Staged kernel certificates compose to the compilation of the whole source. -/
theorem compileArticle_eq {V : Vocab} {src : Source} {k : Nat} {ms : Macros} {bs : List (Nat × List Codes)}
    {ss ss' : List Sentence} {m : List Bool} {s : Segment.St} {d : Doc}
    (h0 : src.findIdx? isBeginDocument = some k)
    (h1 : macrosOf (joinLines (src.take k)) = some ms)
    (h2 : bodyBlocks (src.drop (k + 1)) (linesOffset (src.take (k + 1))) = bs)
    (h3 : lexSeg ms bs [] {} = some (ss, m, s)) (h4 : Standing.expand (ss ++ segFinish s) = ss') (h5 : assemble V ss' = d) :
    compileArticle V src = some d := by
  simp [compileArticle, h0, h1, h2, h3, h4, h5]

end Leanify
