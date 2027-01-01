import Leanify.Doc

/-! # Formal readings

Renders compiled terms as explicit mathematics: quantifiers, domains and
definedness guards are written out. This rendering is for reading only; it is
not part of any certificate. -/
namespace Leanify

def Ty.tex : Ty → String
  | .real => "\\mathbb{R}"
  | .prop => "\\mathrm{Prop}"
  | .fn a b => (match a with | .fn .. => "(" ++ a.tex ++ ")" | _ => a.tex) ++ "\\to " ++ b.tex
  | .base k => s!"\\mathsf\{T}_\{{k}}"
  | .tvar n => s!"\\mathsf\{V}_\{{n}}"
  | .kind _ => "\\mathrm{Type}"
  | .par j => s!"\\alpha_\{{j}}"
  | .tcon c => s!"\\mathsf\{C}_\{{c}}"
  | .tapp f a => f.tex ++ "(" ++ a.tex ++ ")"

/-- The letters of the variables of a reading. -/
def varNames : List String := ["x", "y", "z", "s", "t", "a", "b", "p", "q", "w", "k", "m"]

def FnProp.word : FnProp → String
  | .convex => "convex" | .strictConvex => "strictly\\ convex" | .strictConcave => "strictly\\ concave"
  | .strictAnti => "strictly\\ decreasing" | .monotone => "nondecreasing" | .antitone => "nonincreasing"
  | .bounded => "bounded" | .nonneg => "nonnegative" | .pos => "positive"
  | .differentiable => "differentiable" | .contDiff => "C^1" | .injective => "injective"
  | .lowerSemicont => "lsc" | .upperSemicont => "usc" | .lipschitz => "Lipschitz"

def SetProp.word : SetProp → String
  | .closed => "closed" | .isOpen => "open" | .bounded => "bounded" | .connected => "connected"

def Prim.tex : Prim → String
  | .rpow => "\\operatorname{pow}" | .min => "\\min" | .max => "\\max"
  | .hasDerivWithin => "\\operatorname{HasDeriv}"
  | .intervalIntegral => "\\int" | .intervalIntegrable => "\\operatorname{Int}"
  | .integralOn => "\\int" | .integrableOn => "\\operatorname{Int}"
  | .ae => "\\operatorname{a.e.}"
  | .compact2 => "\\operatorname{compact}" | .convex2 => "\\operatorname{convex}"
  | .symm2 => "\\operatorname{symmetric}" | .continuousOn => "\\operatorname{continuous}"
  | .concaveOn => "\\operatorname{concave}" | .strictMonoOn => "\\operatorname{strictly\\ increasing}"
  | .fnProp k => "\\operatorname{" ++ k.word ++ "}"
  | .setProp k => "\\operatorname{" ++ k.word ++ "}"
  | .realFn k => match k with
    | .exp => "\\exp" | .log => "\\log" | .sin => "\\sin" | .cos => "\\cos" | .tan => "\\tan"
  | .pi => "\\pi"
  | .isInt => "\\mathbb{Z}" | .isNat => "\\mathbb{N}"
  | .floor => "\\operatorname{floor}" | .ceil => "\\operatorname{ceil}"
  | .finSum => "\\sum" | .finProd => "\\prod" | .series => "\\sum"
  | .sumOn => "\\sum" | .prodOn => "\\prod"
  | .seriesConv => "\\operatorname{converges}" | .limAt | .limTop => "\\lim"
  | .limAtConv | .limTopConv => "\\operatorname{exists}"
  | .factorial => "\\operatorname{factorial}" | .binom => "\\binom" | .zpow => "\\operatorname{pow}"
  | .smoothN _ => "\\operatorname{smooth}" | .compactSuppIn _ => "\\operatorname{compactSupportIn}"
  | .supportIn _ => "\\operatorname{supportIn}" | .isCompactN _ => "\\operatorname{compact}"
  | .l2NormN _ => "\\operatorname{L2norm}" | .supNormN _ => "\\operatorname{supnorm}"
  | .integralN _ => "\\operatorname{integral}" | .partialMulti _ => "\\operatorname{partials}"
  | .cardIs => "\\operatorname{card}"
  | .finiteN _ => "\\operatorname{finite}"

/-! ## Printed names

A constant of the vocabulary, and a definition of the article, has a printed name. It is a symbol or a word that stands in front
of the arguments (`\varphi`, `\operatorname{rank}`), or it has a place for each of them: `\lvert #\rvert`, `#1\cup #2`. -/

/-- A part of a printed name. -/
inductive NamePart where
  /-- The place of an argument: `#` and `#1` for the first, `#2` for the second. -/
  | place (k : Nat)
  /-- A sign, or a command without arguments. (`\#` is the number sign, not a place.) -/
  | sign (s : String)
  /-- A subscript or a superscript (`mark`), in braces or of one sign. -/
  | script (mark : Char) (braced : Bool) (body : List NamePart)
  /-- Braces that do not show in print: `{#1}^{\ast #2}`. -/
  | group (body : List NamePart)
  /-- A command with its arguments: `\overline{#}`, `\binom{#1}{#2}`, `\operatorname{rank}`. -/
  | command (cmd : String) (args : List (List NamePart))
  deriving Inhabited

/-- The number of arguments in braces that a command takes. What stands in such an argument needs no parentheses. -/
def commandArity (cmd : String) : Nat :=
  if ["\\binom", "\\frac", "\\tfrac", "\\dfrac", "\\stackrel", "\\overset", "\\underset"].contains cmd then 2
  else if ["\\operatorname", "\\mathrm", "\\mathbb", "\\mathcal", "\\mathfrak", "\\mathsf", "\\mathbf", "\\mathscr", "\\mathit", "\\boldsymbol",
      "\\text", "\\overline", "\\underline", "\\widehat", "\\widetilde", "\\hat", "\\tilde", "\\bar", "\\vec", "\\dot", "\\ddot", "\\check",
      "\\breve", "\\mathring", "\\sqrt"].contains cmd then 1
  else 0

/-- The wide form of an accent that has the width of one sign. -/
def wideAccent (cmd : String) : Option String :=
  match cmd with
  | "\\bar" => some "\\overline" | "\\hat" => some "\\widehat" | "\\tilde" => some "\\widetilde" | "\\vec" => some "\\overrightarrow"
  | _ => none

/-- The parts of a printed name. -/
partial def nameParts (n : String) : List NamePart := (parts n.toList false).1
where
  /-- The parts up to the end, or to the brace that closes the group. -/
  parts (cs : List Char) (inside : Bool) : List NamePart × List Char :=
    match cs with
    | [] => ([], [])
    | '}' :: r => if inside then ([], r) else let (ps, r) := parts r inside; (.sign "}" :: ps, r)
    | _ => let (p, r) := one cs; let (ps, r) := parts r inside; (p :: ps, r)
  one (cs : List Char) : NamePart × List Char :=
    match cs with
    | [] => (.sign "", [])
    | '{' :: r => let (b, r) := parts r true; (.group b, r)
    | '#' :: d :: r => if '1' ≤ d && d ≤ '9' then (.place (d.toNat - 49), r) else (.place 0, d :: r)
    | '#' :: [] => (.place 0, [])
    | '\\' :: c :: r =>
      if !c.isAlpha then (.sign (String.ofList ['\\', c]), r) else
      let w := r.takeWhile Char.isAlpha
      let cmd := String.ofList ('\\' :: c :: w)
      let (as, r') := args (commandArity cmd) (r.drop w.length)
      if as.isEmpty then (.sign cmd, r.drop w.length) else (.command cmd as, r')
    | c :: r =>
      if c != '_' && c != '^' then (.sign (String.singleton c), r) else
      match r with
      | [] => (.sign (String.singleton c), [])
      | '{' :: r => let (b, r) := parts r true; (.script c true b, r)
      | r => let (p, r) := one r; (.script c false [p], r)
  /-- `k` arguments of a command: each stands in braces, or is the next sign (`\bar x`). -/
  args (k : Nat) (cs : List Char) : List (List NamePart) × List Char :=
    match k, cs.dropWhile (· == ' ') with
    | k + 1, '{' :: r => let (b, r) := parts r true; let (bs, r) := args k r; (b :: bs, r)
    | k + 1, c :: r =>
      if ['}', '_', '^', '['].contains c then ([], cs) else
      let (p, r) := one (c :: r); let (bs, r) := args k r; ([p] :: bs, r)
    | _, _ => ([], cs)

/-- The places in the parts of a name. -/
partial def placesIn : List NamePart → List Nat
  | [] => []
  | .place k :: r => k :: placesIn r
  | .sign _ :: r => placesIn r
  | .script _ _ b :: r | .group b :: r => placesIn b ++ placesIn r
  | .command _ as :: r => as.flatMap placesIn ++ placesIn r

/-- The number of arguments that have a place in the name: every one up to the last. -/
def namePlaces (ps : List NamePart) : Nat :=
  let ks := placesIn ps
  match ks.max? with
  | some m => if (List.range m).all ks.contains then m + 1 else 0
  | none => 0

/-- The binding strength of the terms that an operator joins (`none`: `s` joins no terms). -/
def operatorStrength (s : String) : Option Nat :=
  if s == "+" || s == "-" then some 6
  else if s == "\\cdot" || s == "\\," then some 8
  else if ["\\otimes", "\\circ", "\\times", "\\ast", "*", "/", "\\oplus", "\\ominus", "\\odot", "\\star", "\\bullet", "\\diamond", "\\boxtimes",
      "\\boxplus", "\\triangleleft", "\\triangleright", "\\ltimes", "\\rtimes"].contains s then some 7
  else if ["\\vee", "\\wedge", "\\sqcup", "\\sqcap", "\\cup", "\\cap", "\\setminus", "\\bmod", "\\triangle", "\\barwedge", "\\veebar", "\\uplus",
      "\\amalg"].contains s then some 5
  else none

def relationSigns : List String :=
  ["=", "<", ">", "\\le", "\\ge", "\\leq", "\\geq", "\\ne", "\\neq", "\\in", "\\notin", "\\ni", "\\subset", "\\subseteq", "\\supset", "\\supseteq",
   "\\sim", "\\simeq", "\\cong", "\\approx", "\\equiv", "\\asymp", "\\parallel", "\\perp", "\\mid", "\\nmid", "\\trianglelefteq", "\\trianglerighteq",
   "\\lessdot", "\\rightsquigarrow", "\\to", "\\mapsto", "\\rightarrow", "\\leftrightarrow", "\\iff", "\\Rightarrow", "\\Leftrightarrow", "\\prec",
   "\\preceq", "\\succ", "\\succeq", "\\ll", "\\gg", "\\vdash", "\\models", "\\propto", "\\sqsubseteq", "\\land", "\\lor"]

def openingSigns : List String := ["(", "[", "\\{", "\\langle", "\\lfloor", "\\lceil", "\\lvert", "\\lVert"]
def closingSigns : List String := [")", "]", "\\}", "\\rangle", "\\rfloor", "\\rceil", "\\rvert", "\\rVert"]

/-- The least binding strength that a sign of a name asks of what stands on its left and on its right. -/
def sideStrengths (s : String) : Nat × Nat :=
  -- (`f(x)`: what stands in front of a bracket is applied)
  if openingSigns.contains s || ["\\bigl", "\\Bigl", "\\left"].contains s then (10, 0)
  else if closingSigns.contains s || ["\\bigr", "\\Bigr", "\\right"].contains s then (0, 10)
  else if [",", ";", ":", ".", "|", "\\|", "\\colon", "\\dots", "\\ldots"].contains s then (0, 0)
  else if relationSigns.contains s then (5, 5)
  else if s == "+" || s == "-" then (6, 7)
  else if s == "\\cdot" || s == "\\," then (8, 9)
  else if ["\\sum", "\\prod", "\\int", "\\iint", "\\coprod", "\\bigcup", "\\bigcap", "\\bigoplus", "\\bigotimes", "\\bigvee", "\\bigwedge",
      "\\bigsqcup"].contains s then (10, 7)
  else (10, 10)

/-- `\text{ on }`, `\stackrel{d}{=}`: a command that stands between two terms as a relation does. -/
def relationCommand (c : String) : Bool := ["\\text", "\\stackrel", "\\overset", "\\underset"].contains c

/-- The scripts at the end of a printed term (`x_{1}^{2}`: both; a prime is a superscript). -/
partial def endScripts (s : String) : List Char := go s.toList.reverse
where
  go (cs : List Char) : List Char :=
    match cs with
    | '\'' :: _ => ['^']
    | '}' :: r => match before r 1 with
      | m :: r => if m == '^' || m == '_' then m :: go r else []
      | [] => []
    | c :: r =>
      -- (`x^2`, `C^\top`)
      let r := if c.isAlpha then (let r' := r.dropWhile Char.isAlpha; if r'.head? == some '\\' then r'.drop 1 else r) else r
      match r with
      | m :: r => if (m == '^' || m == '_') && r.head? != some '\\' then m :: go r else []
      | [] => []
    | [] => []
  /-- What stands before the brace that opens the group. -/
  before (cs : List Char) (d : Nat) : List Char :=
    match cs with
    | [] => []
    | '}' :: '\\' :: r | '{' :: '\\' :: r => before r d
    | '}' :: r => before r (d + 1)
    | '{' :: r => if d == 1 then r else before r (d - 1)
    | _ :: r => before r d

/-- An argument as it is printed, with what decides about the parentheses around it. -/
structure PrintedArg where
  text : String
  /-- `Tm.strength`. -/
  strength : Nat := 10
  /-- It goes on to the right (`Tm.openEnd`). -/
  openEnd : Bool := false
  /-- A function written out, which has parentheses of its own. -/
  function : Bool := false
  deriving Inhabited

/-- Whether a printed term is one sign, `x` or `\alpha`. -/
def oneSign (s : String) : Bool := match nameParts s with | [.sign _] | [.command ..] => true | _ => false

/-- The text without its first and its last sign, the parentheses around it. -/
def unparen (s : String) : String := ((s.drop 1).dropEnd 1).toString

def endsInDigit (s : String) : Bool := s.toList.getLast?.any Char.isDigit

/-- The name with its arguments in their places. An argument has parentheses unless it is one sign, or binds more tightly than the signs beside
its place. An argument without a text is `\cdot`. -/
partial def fillName (ps : List NamePart) (args : Array PrintedArg) : String := go [] ps [] false
where
  /-- The parts `ps`, with the parts on their left (the nearest first) and on their right. The braces of a group are signs beside it. -/
  go (left ps right : List NamePart) (script : Bool) : String :=
    match ps with
    | [] => ""
    | p :: rest =>
      let braces (b : List NamePart) (script : Bool) := go [.sign "{"] b [.sign "}"] script
      let here := match p with
        | .place k => place (args.getD k { text := "\\cdot" }) left (rest ++ right) script
        | .sign s => s
        | .script m braced b =>
          String.singleton m ++ (if braced || !(placesIn b).isEmpty then "{" ++ braces b true ++ "}" else braces b true)
        | .group b => "{" ++ go left b (rest ++ right) script ++ "}"
        | .command c as =>
          let as := as.map (braces · false)
          -- (`\overline{x+y}`)
          let c := if as.all (oneSign ·) then c else (wideAccent c).getD c
          c ++ String.join (as.map fun a => "{" ++ a ++ "}")
      let after := go (p :: left) rest right script
      -- (`\dim V`: a command ends before a letter)
      let command := match p with | .sign s => s.length > 1 && s.startsWith "\\" && s.toList.getLast?.any Char.isAlpha | _ => false
      if command && after.toList.head?.any Char.isAlpha then here ++ " " ++ after else here ++ after
  place (a : PrintedArg) (left right : List NamePart) (script : Bool) : String :=
    let beside (ps : List NamePart) : List NamePart := ps.dropWhile fun p => p matches .sign " "
    let l := beside left
    let r := beside right
    let isPlace (ps : List NamePart) : Bool := match ps.head? with | some (.place _) => true | _ => false
    -- (indices side by side, `a_{ij}`)
    let needL := if script && isPlace l then 0 else needLeft l
    let (needR, mark) := if script && isPlace r then (0, none) else needRight r
    let loose := a.strength < max needL needR || (a.text.startsWith "-" && (needL ≥ 6 || needR ≥ 7)) || (a.openEnd && needR ≥ 6) ||
      match mark with
      | some '_' => !(endScripts a.text).isEmpty
      | some '!' => (endScripts a.text).contains '^' || a.text.endsWith "!"
      | some _ => (endScripts a.text).contains '^'
      | none => false
    let sides (s : NamePart) (xs : List String) : Bool := match s with | .sign x => xs.contains x | _ => false
    let enclosed := l.head?.any (sides · ["(", "[", "{"]) && r.head?.any (sides · [")", "]", "}", "\\bigr", "\\Bigr", "\\right"])
    let t := if loose then "(" ++ a.text ++ ")" else if a.function && enclosed then unparen a.text else a.text
    -- (`2n` at `n=3`)
    let factor := (t.toList.head?.any Char.isDigit) && match left with
      | .sign "\\," :: .place k :: _ => (args[k]?).any (endsInDigit ·.text)
      | .sign "\\," :: .sign s :: _ | .sign s :: _ => endsInDigit s
      | _ => false
    let t := if factor then "\\cdot " ++ t else t
    -- (`a_{12,3}`)
    if script && isPlace r && !(t.length == 1 && nextIsOne r) then t ++ "," else t
  nextIsOne (r : List NamePart) : Bool := match r.head? with
    | some (.place k) => (args[k]?).any (·.text.length == 1)
    | _ => false
  needLeft (l : List NamePart) : Nat :=
    match l with
    | [] => 0
    | .sign " " :: r => needLeft r
    -- (`\dim_{K}V`: the sign that has the script)
    | .script .. :: r => needLeft r
    | .place _ :: _ | .group _ :: _ => 10
    | .command c _ :: _ => if relationCommand c then 5 else 10
    | .sign s :: r =>
      -- (`C^{\ast n}`: the operator says what the script is; `C^{\ast (n+1)}`)
      let first := match r.dropWhile (fun p => p matches .sign " ") with | [.sign "{"] => true | _ => false
      -- (`\left]a,b\right[`: the sign after `\left` opens)
      if s == "{" || r.head?.any (fun p => p matches .sign "\\left") then 0
      else if first && (operatorStrength s).isSome then (if s == "-" then 8 else 7)
      else (sideStrengths s).2
  /-- The strength that the parts on the right ask for, and the script or the sign that would take the end of the argument. -/
  needRight (r : List NamePart) : Nat × Option Char :=
    match r with
    | [] => (0, none)
    | .sign " " :: r => needRight r
    | .script m .. :: _ => (10, some m)
    | .place _ :: _ | .group _ :: _ => (10, none)
    | .command c _ :: _ => (if relationCommand c then 5 else 10, none)
    | .sign s :: r =>
      if s == "}" then (0, none)
      else if s == "'" then (10, some '^')
      else if s == "!" then (10, some '!')
      -- (`f|_{A}`)
      else if s == "|" && (r.head?.any fun p => p matches .script ..) then (10, none)
      else ((sideStrengths s).1, none)

/-- The parts of a name outside of its brackets, without its spaces. -/
partial def topParts (ps : List NamePart) : List NamePart := (go 0 ps).1
where
  go (d : Nat) (ps : List NamePart) : List NamePart × Nat :=
    match ps with
    | [] => ([], d)
    | .group b :: r => let (xs, d) := go d b; let (ys, d) := go d r; (xs ++ ys, d)
    | .sign " " :: r => go d r
    -- (`\left]a,b\right[`: the sign after `\left` opens)
    | .sign "\\left" :: .sign _ :: r => let (ys, e) := go (d + 1) r; (if d == 0 then .sign "(" :: ys else ys, e)
    | .sign "\\right" :: .sign _ :: r => let (ys, e) := go (d - 1) r; (if d == 1 then .sign ")" :: ys else ys, e)
    | .sign s :: r =>
      let d' := if openingSigns.contains s then d + 1 else if closingSigns.contains s then d - 1 else d
      let (ys, e) := go d' r
      (if d' == 0 || d == 0 then .sign s :: ys else ys, e)
    | p :: r => let (ys, e) := go d r; (if d == 0 then p :: ys else ys, e)

/-- The signs of a name outside of its brackets, without scripts and without `!`. -/
def outerSigns (ps : List NamePart) : List NamePart :=
  (topParts ps).filter fun p => match p with
    | .sign s => !(openingSigns ++ closingSigns ++ ["!", "'", "\\bigl", "\\bigr", "\\Bigl", "\\Bigr"]).contains s
    | .script .. => false
    | _ => true

/-- How a name binds with its arguments in place. A name with a relation says something, `x\mid y`, and binds as a statement about its two
sides does. Two signs side by side bind as `-x` does: `(\mathbb{E}T_{n})^{2}` is not `\mathbb{E}T_{n}^{2}` (for `\deg #`: `nameEnd`). -/
def nameStrength (ps : List NamePart) : Nat :=
  let top := topParts ps
  if top.any fun p => match p with | .sign s => s == "\\exists" || relationSigns.contains s | .command c _ => relationCommand c | _ => false then 10 else
  let signs := (top.drop 1).filterMap fun p => match p with | .sign s => operatorStrength s | _ => none
  let two := (outerSigns ps).length > 1 && !(top.getLast? matches some (.place _))
  signs.foldl min (if two || top.head? matches some (.sign "-") then 9 else 10)

/-- The end of a name: whether it goes on to the right (`\deg #`, `\sum_{v\in V(#)}\deg(v)`), and the place that it ends with. -/
def nameEnd (ps : List NamePart) : Bool × Option Nat :=
  let top := topParts ps
  match top.getLast? with
  | some (.place k) =>
    let joins := top.any fun p => match p with
      | .sign s => (operatorStrength s).isSome || relationSigns.contains s
      | .command c _ => relationCommand c
      | _ => false
    (top.length > 1 && !joins, some k)
  | _ => (top.head? matches some (.sign "\\sum") | some (.sign "\\prod"), none)

/-- The Latin letters that stand in a name as symbols: `x` in `x^{\overline{#}}`, `T` in `T_x`. The letters of a word
(`\operatorname{max}`) and of an accent are none. -/
partial def nameLetters (ps : List NamePart) : List String :=
  ps.flatMap fun p => match p with
    | .sign s => if s.length == 1 && s.toList.all Char.isAlpha then [s] else []
    | .script _ _ b | .group b => nameLetters b
    | .place _ | .command .. => []

/-- The parts of a name without its braces. Signs that look the same are one: `\ast` and `*`, an accent and its wide form. -/
partial def flatParts (ps : List NamePart) : List NamePart := ps.flatMap fun p => match p with
  | .group b => flatParts b
  | .sign " " => []
  | .sign "\\ast" => [.sign "*"]
  | .command c as => [.command ((wideAccent c).getD c) as]
  | p => [p]

/-- What two names share that cannot be told apart in a reading: the name without the places at its end (`B` for `B_{#}`), and with `\cdot`
in the others. -/
partial def nameKey (n : String) : String :=
  let ps := (flatParts (nameParts n)).reverse.dropWhile (fun p => match p with
    | .script _ _ b => !(placesIn b).isEmpty && b.all fun q => match q with | .place _ | .sign "," => true | _ => false
    | _ => false) |>.reverse
  if ps.isEmpty then n else text ps
where
  text (ps : List NamePart) : String := String.join <| ps.map fun p => match p with
    | .place _ => "\\cdot"
    | .sign s => s
    | .script m _ b => String.singleton m ++ "{" ++ text (flatParts b) ++ "}"
    | .group b => text b
    | .command c as => c ++ String.join (as.map fun a => "{" ++ text (flatParts a) ++ "}")

/-- What stands in the places of the name `n` where it looks as the name `g`: `x` for `#^{\ast}` and `x^*`, `s` and `2` for `#1^{#2}` and `s^2`,
`\tau` for `\hat{#}` and `\hat\tau`. -/
partial def signsAt (n g : List NamePart) : Option (List String) :=
  let digits (p : NamePart) : String := match p with | .sign s => if s.toList.all Char.isDigit then s else "" | _ => ""
  let sign (p : NamePart) : Option (List String) := match p with
    | .place _ => some []
    | .sign s => if s.toList.getLast?.any Char.isAlphanum then some [s] else none
    | _ => none
  match flatParts n, flatParts g with
  | [], [] => some []
  | [.place _], p :: g => if g.isEmpty then sign p else if (p :: g).all (digits · != "") then some [String.join ((p :: g).map digits)] else none
  | .place _ :: n, p :: g => do some ((← sign p) ++ (← signsAt n g))
  | .sign s :: n, .sign t :: g => if s == t then signsAt n g else none
  | .script m _ a :: n, .script m' _ b :: g => if m == m' then do some ((← signsAt a b) ++ (← signsAt n g)) else none
  | .command c as :: n, .command c' bs :: g => if c == c' && as.length == bs.length then do
      some ((← (as.zip bs).mapM fun (a, b) => signsAt a b).flatten ++ (← signsAt n g)) else none
  | _, _ => none

/-- The types of the arguments of a function. -/
def Ty.argTypes : Ty → List Ty
  | .fn a b => a :: b.argTypes
  | _ => []

/-- The constants of a vocabulary, or the definitions of an article, as the readings print them. -/
structure PrintNames where
  /-- The printed name (`NamePart`). -/
  name : Nat → String
  type : Nat → Ty := fun _ => .prop
  /-- The classes that a constant needs of its types, which name all of them. -/
  needs : Nat → List Ty := fun _ => []
  lean : Nat → String := fun _ => ""
  /-- The names of all definitions of the article (`nameKey`), and their parts. -/
  keys : List String := []
  parts : List (List NamePart) := []
  /-- The definitions of the article that have the printed name of an earlier one and say something else (each result may define its own
  `m`; a family that is given on a further range goes on with the earlier one, `Doc.goesOn`). -/
  again : List Nat := []
  /-- The letters of the types that the article binds. -/
  letters : List String := []
  /-- The classes of the structures that are made with a type (the pairs of the elements of two types): such a type has the others in it. -/
  made : List Nat := []
  /-- The constants that the term has at several lists of types. -/
  several : List Nat := []
  /-- The letters of the variables of a reading, in the order in which it takes them, and the letter with a number for all others. -/
  vars : List String := varNames
  more : String := "v"
  deriving Inhabited

/-- Whether the article defines a symbol, or a word, that is printed as the notation `n` of the language. -/
def PrintNames.defines (gs : PrintNames) (n : String) : Bool := gs.keys.contains (nameKey n)

/-- The natural numbers (with `0`) and the integers. Where the article has a set of its own with the symbol (`We write $\mathbb{N}$ for the set
of positive integers.`), they are written out. -/
def PrintNames.numbers (gs : PrintNames) (p : Prim) : String :=
  if !gs.defines p.tex then p.tex else if p == .isInt then "\\{\\dots,-1,0,1,\\dots\\}" else "\\{0,1,2,\\dots\\}"

/-- The name of a variable that is bound inside `k` others. -/
def PrintNames.var (N : PrintNames) (k : Nat) : String := N.vars.getD k s!"{N.more}_\{{k + 1 - N.vars.length}}"

/-- The number of arguments that the name takes in: those with a place, or the two sides of an operation. The others stand in parentheses
behind it. -/
def PrintNames.own (N : PrintNames) (i : Nat) : Nat :=
  let n := N.name i
  if n.isEmpty then 1
  else if ["+", "\\cdot", "/", "^"].contains n then 2
  else if n == "-" then (match N.type i with | .fn a (.fn b _) => if a == b then 2 else 1 | _ => 1)
  else namePlaces (nameParts n)

/-- The names of constants that stand for an operation or place their arguments (`+`,
`#^{-1}`, `\int_0^1`): such a constant is not written alone, as a function. -/
def placedName (n : String) : Bool :=
  n.isEmpty || !(placesIn (nameParts n)).isEmpty || ["+", "-", "\\cdot", "/", "^"].contains n ||
    n.startsWith "\\int" || n.startsWith "\\sum" || n.startsWith "\\prod"

/-! ## Terms -/

/-- The head of an application and its arguments. Definedness guards are not shown, and do not stand between them. -/
partial def Tm.spine (t : Tm) (args : List Tm := []) : Tm × List Tm :=
  match t with
  | .app f x => f.spine (x :: args)
  | .guard _ e => e.spine args
  | _ => (t, args)

/-- The term without the guards around it. -/
def Tm.unguarded : Tm → Tm
  | .guard _ e => e.unguarded
  | t => t

/-- A function applied to arguments, `(x\mapsto P(x))(a)`, as its body at them, `P(a)`, and the number of the functions of one variable among
them: the reading passes over a letter for each. -/
partial def Tm.betaSpine (t : Tm) (k : Nat := 0) : Tm × Nat :=
  match t.spine with
  | (.lam t d b, a :: rest) =>
    let u := (a :: rest).foldl (init := Tm.lam t d b) fun f a => match f.unguarded with | .lam _ _ b => Tm.subst a 0 b | f => .app f a
    u.betaSpine (if rest.isEmpty then k + 1 else k)
  | _ => (t, k)

/-- The body of a function of one variable. -/
def Tm.lamBody (f : Tm) : Tm :=
  match f.unguarded with
  | .lam _ _ b => b
  | f => .app (Tm.shift 1 0 f) (.loc 0)

/-- A numeral or a quotient of numerals (displayed without its coercion to an interval
type, `[0,1]`). -/
def Tm.isNumeral : Tm → Bool
  | .num _ => true
  | .div x y => x.isNumeral && y.isNumeral
  | _ => false

/-- The types of the variables of the set of all elements of a type, `\mathbb{R}`, or of several, `X\times Y`. -/
def Tm.wholeTypes : Tm → Option (List Ty)
  | .lam t .tt .tt => some [t]
  | .lam t .tt b => b.wholeTypes.map (t :: ·)
  | _ => none

/-- An operation without its last arguments as a function of them: `(z\mapsto z!!)`. `ty` is the type of its head, `given` the number of the
arguments that it has. -/
def Tm.withMissing (t : Tm) (ty : Ty) (given missing : Nat) : Option Tm :=
  let as := (ty.argTypes.drop given).take missing
  if as.length < missing then none else
  let body := (List.range missing).foldr (fun k (f : Tm) => .app f (.loc k)) (Tm.shift missing 0 t)
  some (as.foldr (fun a b => .lam a .tt b) body)

/-- The parts of a condition. -/
def Tm.allConjuncts : Tm → List Tm
  | .and p q => p.allConjuncts ++ q.allConjuncts
  | .tt => []
  | p => [p]

/-- `p` and `q`, with `q` as the last condition. An implication of an implication, `A\Rightarrow (B\Rightarrow C)`, is printed as `A\land B\Rightarrow C`: a row of
arrows, `A\Rightarrow B\Rightarrow C`, says to many readers that `A\Rightarrow B` and `B\Rightarrow C`. -/
def Tm.andLast (p q : Tm) : Tm :=
  match p with
  | .and a b => .and a (b.andLast q)
  | p => .and p q

/-- Whether `t` takes each value at finitely many points only: the variable `loc 0` with signs, powers, and sums and products with numbers
(`2y-1`, `y^2/2`). -/
def Tm.finiteToOne : Tm → Bool
  | .loc 0 => true
  | .neg t => t.finiteToOne
  | .add s t | .sub s t => (s.finiteToOne && !Compile.occursLoc 0 t) || (t.finiteToOne && !Compile.occursLoc 0 s)
  | .mul s t => (match s with | .num n => n != 0 && t.finiteToOne | _ => false) || (match t with | .num n => n != 0 && s.finiteToOne | _ => false)
  | .div s t => match t with | .num n => n != 0 && s.finiteToOne | _ => false
  | .powNat t n => n != 0 && t.finiteToOne
  | _ => false

/-- The conditions on the variable of a limit, which is a limit within the points where its expression is defined: `n\in \mathbb{N}` for a
sequence, `0<x` for a function on the positive numbers. A single point that is left out does not matter, and at infinity (`top`) no lower
bound does. -/
def limDomain (D : Tm) (top : Bool) : List Tm :=
  let free (t : Tm) : Bool := !Compile.occursLoc 0 t
  let cs := D.lamBody.allConjuncts.eraseDups.filter fun c => match c with
    | .not (.eq s t) => !((s.finiteToOne && free t) || (t.finiteToOne && free s))
    | .le c (.loc 0) | .lt c (.loc 0) => !(top && free c)
    | c => !free c
  let nat := cs.contains (.app (.prim .isNat) (.loc 0))
  cs.filter fun c => !(nat && c == .app (.prim .isInt) (.loc 0))

/-- The name of a type that the article binds, from the name of its variable: a capital. -/
def typeName (v : String) : String := if v.length == 1 then v.toUpper else v

/-- `t` without its last `k` arguments, when they are the variables bound last, in order
(`y(s,t)` under `∀s, ∀t`: `y`), through definedness guards. -/
partial def Tm.dropBoundArgs (k : Nat) (t : Tm) (i : Nat := 0) : Option Tm :=
  if i == k then some t else match t with
  | .guard _ e => e.dropBoundArgs k i
  | .app g (.loc j) => if j == i then g.dropBoundArgs k (i + 1) else none
  | _ => none

/-- The types that the arguments of a constant do not show, of those that the constant is about (`\dim_{K}(V)`: the field). A type of pairs
shows its two types where the statement has one such type. -/
def hiddenTypes (cs : PrintNames) (i : Nat) (tys : List Ty) (given : Nat) : List Ty :=
  let ty := cs.type i
  let needs := cs.needs i
  let shown := ((ty.argTypes.take given).foldl Ty.parsInto [])
  let all := (Ty.parsInto (needs.foldl Ty.parsInto []) ty).reverse
  let made := needs.any fun c => match c.conApp with | some (k, _) => cs.made.contains k | none => false
  if made && !cs.several.contains i then [] else
  (all.filter fun j => !shown.contains j).filterMap (tys[·]?)

/-- The same for a definition of the article. -/
def hiddenArticleTypes (gs : PrintNames) (i : Nat) (σ : List (Nat × Ty)) (given : Nat) : List Ty :=
  let shown := ((gs.type i).argTypes.take given).flatMap Ty.tvars
  (σ.filter fun e => !shown.contains e.1).map (·.2)

/-- Whether a function can be written alone, by its name (`y`, `\operatorname{copula}(x)`):
a variable, a definition or a constant, or one applied to arguments, with the names of the
definitions and constants that are written around their arguments left out, and those that are about types which only their next
arguments show. -/
def Tm.namedFn (cs gs : PrintNames) (t : Tm) : Bool :=
  let const (i n : Nat) : Bool :=
    let nm := cs.name i
    if n == 0 then !placedName nm
    else !(nm.isEmpty || cs.own i > n || ["#1", "#2", "#3"].any (fun s => (nm.splitOn s).length > 1) ||
      ["+", "-", "\\cdot", "/", "^"].contains nm || nm.startsWith "\\int" || nm.startsWith "\\sum" || nm.startsWith "\\prod")
  match t.spine with
  | (.loc _, _) => true
  | (.glob i, args) => args.length > 0 || gs.own i == 0
  | (.globAt i σ, args) => (args.length > 0 || gs.own i == 0) && (hiddenArticleTypes gs i σ args.length).isEmpty
  | (.const i, args) => const i args.length
  | (.constAt i tys, args) =>
    const i args.length && (hiddenTypes cs i tys args.length).isEmpty && !(args.isEmpty && !tys.isEmpty)
  | _ => false

/-- Pointwise equality of two functions, `∀s, ∀t, y(s,t)=f(x)(s)(t)`, read as the equality of
the functions, `y=f(x)`: the number of binders and the two functions (under the binders,
which neither mentions). Only where each side is the function applied to the bound variables,
in order, and nothing else mentions them. -/
partial def Tm.pointwiseEq (cs gs : PrintNames) (t : Tm) (k : Nat := 0) : Option (Nat × Tm × Tm) :=
  match t with
  | .all (.kind _) _ => none
  | .all _ b => b.pointwiseEq cs gs (k + 1)
  | .eq l r =>
    if k == 0 then none else
    match l.dropBoundArgs k, r.dropBoundArgs k with
    | some f, some g =>
      if (List.range k).any (fun j => Compile.occursLoc j f || Compile.occursLoc j g) then none
      else if f.namedFn cs gs && g.namedFn cs gs then some (k, f, g) else none
    | _, _ => none
  | _ => none

/-- The binding strength of a type, for the parentheses around it. -/
def typesStrength (ts : List Ty) : Nat := match ts with | [.fn ..] => 5 | [_] => 10 | _ => 7

/-- The binding strength of a term as it is printed, for the parentheses around it: propositions (1–4), relations and the operations of
lattices and sets (5), sums (6), operations as `\otimes` and `\circ` (7), products and fractions (8), signs (9), and everything else (10). Quantifiers and
descriptions go on to the right (0). -/
partial def Tm.strength (cs gs : PrintNames) (t : Tm) : Nat :=
  -- (a name without places, `\dim_H C`, `-\infty`, also with arguments behind it)
  let named (N : PrintNames) (i n : Nat) : Nat := if n == N.own i || N.own i == 0 then nameStrength (nameParts (N.name i)) else 10
  match t with
  | .iff .. => 1 | .imp .. => 2 | .or .. => 3 | .and .. => 4
  -- (an equality of functions, `Tm.pointwiseEq`, is an equation)
  | .all .. => if (t.pointwiseEq cs gs).isSome then 5 else 0
  | .ex .. | .the .. | .app (.prim .ae) (.lam ..) => 0
  | .eq .. | .lt .. | .le .. => 5
  | .add .. | .sub .. => 6
  | .mul .. | .div .. => 8
  | .neg .. => 9
  | .guard _ e => e.strength cs gs
  -- (`\begin{cases}…\end{cases}` has a brace on its left only)
  | .cases .. => 5
  | .lam .. => match t.wholeTypes with | some ts => typesStrength ts | none => 10
  | .app .. =>
    match t.spine with
    | (.lam .., _) => t.betaSpine.1.strength cs gs
    | (.const i, args) | (.constAt i _, args) =>
      let n := cs.name i
      match n, args with
      | "", [x] => x.strength cs gs
      | "+", [_, _] => 6
      | "\\cdot", [_, _] | "/", [_, _] => 8
      | "-", _ => if args.length != cs.own i then 10 else if args.length == 1 then 9 else 6
      | _, _ => named cs i args.length
    | (.glob i, args) | (.globAt i _, args) => named gs i args.length
    -- (`(\partial^{(1,0)}f(x,y))^{2}`)
    | (.the _ (.app (.app (.prim (.partialMulti _)) _) _), _) => 9
    | _ => 10
  | .const i | .constAt i _ => named cs i 0
  | .glob i | .globAt i _ => named gs i 0
  | _ => 10

/-- The body of a sum, a product or a limit goes on to the right: it takes in a factor that is written behind it. So
`(\sum_{k=1}^{n}k)\,n` has parentheses, and `n\,\sum_{k=1}^{n}k` needs none. The same holds of `\deg x`. -/
partial def Tm.openEnd (cs gs : PrintNames) (t : Tm) : Bool :=
  match t with
  | .app (.app (.app (.prim .finSum) _) _) _ | .app (.app (.app (.prim .finProd) _) _) _
  | .app (.app (.prim .sumOn) _) _ | .app (.app (.prim .prodOn) _) _ | .app (.app (.prim .series) _) _
  | .app (.app (.app (.prim .limAt) _) _) _ | .app (.app (.prim .limTop) _) _ => true
  | .mul _ y => y.openEnd cs gs
  | .neg x => x.openEnd cs gs
  | .guard _ e => e.openEnd cs gs
  | .app .. =>
    let named (N : PrintNames) (i : Nat) (args : List Tm) : Bool :=
      if args.length != N.own i then false else
      match nameEnd (nameParts (N.name i)) with
      | (true, _) => true
      | (_, some k) => (args[k]?).any (·.openEnd cs gs)
      | _ => false
    match t.spine with
    | (.lam .., _) => t.betaSpine.1.openEnd cs gs
    | (.const i, args) | (.constAt i _, args) =>
      match cs.name i, args with
      | "\\sum", [_, _, _] | "\\prod", [_, _, _] => true
      | "\\cdot", [_, y] | "", [y] | "-", [y] => y.openEnd cs gs
      | _, _ => named cs i args
    | (.glob i, args) | (.globAt i _, args) => named gs i args
    | _ => false
  | _ => false

/-- Whether a sum, a product or a limit stands at the end of the term. In front of `+` and `-` the term has parentheses, `(\sum_{k=1}^{n}k)+1`: they say
that the 1 is not in the sum. -/
partial def Tm.endsInSum (cs : PrintNames) (t : Tm) : Bool :=
  match t with
  | .app (.app (.app (.prim .finSum) _) _) _ | .app (.app (.app (.prim .finProd) _) _) _
  | .app (.app (.prim .sumOn) _) _ | .app (.app (.prim .prodOn) _) _ | .app (.app (.prim .series) _) _
  | .app (.app (.app (.prim .limAt) _) _) _ | .app (.app (.prim .limTop) _) _ => true
  | .add _ y | .sub _ y | .mul _ y | .neg y | .guard _ y => y.endsInSum cs
  | .app .. => match t.spine with
    | (.lam .., _) => t.betaSpine.1.endsInSum cs
    | (.const i, args) | (.constAt i _, args) => match cs.name i, args with
      | "\\sum", [_, _, _] | "\\prod", [_, _, _] => true
      | "+", [_, y] | "-", [_, y] | "\\cdot", [_, y] | "-", [y] | "", [y] => y.endsInSum cs
      | n, _ => (n.startsWith "\\sum_" || n.startsWith "\\prod_") && args.length == cs.own i
    | _ => false
  | _ => false

/-- An integral, whose `dx` would take an exponent. -/
partial def Tm.isIntegral (cs : PrintNames) (t : Tm) : Bool :=
  match t.unguarded with
  | .app (.app (.prim .integralOn) _) _ | .app (.app (.app (.prim .intervalIntegral) _) _) _ => true
  | .app .. => match t.spine with
    | (.lam .., _) => t.betaSpine.1.isIntegral cs
    | (.const i, args) | (.constAt i _, args) => (cs.name i).startsWith "\\int" && !args.isEmpty
    | _ => false
  | _ => false

/-- Whether the term is printed as a function written out, `(z\mapsto f(z))`. -/
partial def Tm.writtenOut (cs : PrintNames) (t : Tm) : Bool :=
  let const (i : Nat) (tys : List Ty) (args : List Tm) : Bool :=
    match cs.name i, args with
    | "", [x] => x.writtenOut cs
    | _, _ => args.length < cs.own i && cs.own i ≤ ((cs.type i).instPars tys).argTypes.length
  match t.spine with
  | (.lam .., []) => t.unguarded.wholeTypes.isNone
  | (.lam .., _) => t.betaSpine.1.writtenOut cs
  | (.const i, args) => const i [] args
  | (.constAt i tys, args) => const i tys args
  | _ => false

/-- Whether the term shows the type of its variable `loc k`: the variable is an argument of a variable, or of a definition that is not one for
every type, or it stands beside another variable. -/
partial def Tm.showsType (gs : PrintNames) (k : Nat) (t : Tm) : Bool :=
  let is (a : Tm) : Bool := a.unguarded == .loc k
  let other (a : Tm) : Bool := match a.spine with | (.loc j, _) => j != k | _ => false
  match t with
  | .app .. =>
    let (h, args) := t.spine
    let fixed (j : Nat) : Bool := match h with
      | .loc i => i != k
      | .prim _ => true
      | .glob i => ((gs.type i).argTypes[j]?).any (·.tvars.isEmpty)
      | _ => false
    (args.zipIdx.any fun (a, j) => is a && fixed j) || h.showsType gs k || args.any (·.showsType gs k)
  | .eq x y => (is x && other y) || (is y && other x) || x.showsType gs k || y.showsType gs k
  | .lam _ d b => d.showsType gs (k + 1) || b.showsType gs (k + 1)
  | .all _ b | .ex _ b | .the _ b => b.showsType gs (k + 1)
  | .add x y | .sub x y | .mul x y | .div x y | .lt x y | .le x y | .and x y | .or x y | .imp x y | .iff x y =>
    x.showsType gs k || y.showsType gs k
  | .guard _ e => e.showsType gs k
  | .neg x | .abs x | .powNat x _ | .not x => x.showsType gs k
  | .cases c v r => c.showsType gs k || v.showsType gs k || r.showsType gs k
  | _ => false

/-- The symbol of a class that a hypothesis `P(x)` says the bound variable `x` is in
(`\mathcal{C}(x)`: `\mathcal{C}`; `x\in \mathbb{Z}`: `\mathbb{Z}`): a definition or a constant
named by a symbol, not by a word (`\operatorname{…}`, `\text{…}`). -/
def classSymbol (cs gs : PrintNames) : Tm → Option String
  | .app (.prim .isInt) (.loc 0) => some (gs.numbers .isInt)
  | .app (.prim .isNat) (.loc 0) => some (gs.numbers .isNat)
  | .app (.glob i) (.loc 0) => let n := gs.name i; if symbolic n then some n else none
  | .app (.const i) (.loc 0) => let n := cs.name i; if symbolic n && !placedName n then some n else none
  | .guard _ e => classSymbol cs gs e
  | _ => none
where
  symbolic (n : String) : Bool :=
    !(n.isEmpty || n.startsWith "\\operatorname" || n.startsWith "\\text" || n.startsWith "\\mathrm" || n.contains '#')

/-- Whether a hypothesis of the variable bound last says which object it is: `x=e`, or as an
equality of functions `y=\operatorname{coupling}(x)` (`Tm.pointwiseEq`), with `e` free of it. -/
def Tm.fixesVar (cs gs : PrintNames) (p : Tm) : Bool :=
  match p.betaSpine.1 with
  | .eq (.loc 0) e | .eq e (.loc 0) => !Compile.occursLoc 0 e
  | q => match q.pointwiseEq cs gs with
    | some (k, .loc i, g) | some (k, g, .loc i) => i == k && !Compile.occursLoc k g
    | _ => false

/-- The head of a universal binder over `t` whose body is `b` (`\forall x\in T,\ `), and what
remains of the body. A hypothesis of the bound variable is written in the head:
`\forall x\in \mathcal{C},\ ` for `∀x∈T, \mathcal{C}(x) ⇒ B` (a class with a symbol), else
`\forall x\in \mathbb{R}\text{ with }0<x,\ `, and a class before more hypotheses is the domain
(`\forall x\in \mathbb{Z}\text{ with }0<x,\ `). A type of functions (`[0,1]\to [0,1]\to \mathbb{R}`)
is left out where the hypothesis says which function the variable is (`Tm.fixesVar`):
`\forall y\text{ with }y=\operatorname{copula}(x),\ `. -/
def binderHead (cs gs : PrintNames) (ls : List String) (render : List String → Tm → String)
    (t : Ty) (b : Tm) : String × Tm :=
  let v := gs.var ls.length
  let plain := "\\forall " ++ v ++ "\\in " ++ t.tex ++ ",\\ "
  match b with
  | .imp p q =>
    if !Compile.occursLoc 0 p then (plain, b) else
    -- (a predicate applied to the variable is read as its body at it)
    let p := p.betaSpine.1
    match classSymbol cs gs p with
    | some c => ("\\forall " ++ v ++ "\\in " ++ c ++ ",\\ ", q)
    | none =>
    -- (a class and more: `\forall x\in \mathbb{Z}\text{ with }0<x,\ `)
    match p.conjuncts with
    | c :: r :: rs =>
      match classSymbol cs gs c with
      | some s =>
        let rest := (r :: rs).dropLast.foldr Tm.and ((r :: rs).getLast?.getD r)
        let h := render (v :: ls) rest
        let h := if rest.strength cs gs < 3 then "(" ++ h ++ ")" else h
        ("\\forall " ++ v ++ "\\in " ++ s ++ "\\text{ with }" ++ h ++ ",\\ ", q)
      | none => withHyp v p q
    | _ => withHyp v p q
  | _ => (plain, b)
where
  withHyp (v : String) (p q : Tm) : String × Tm :=
      let dom := match t with | .fn .. => if p.fixesVar cs gs then "" else "\\in " ++ t.tex | _ => "\\in " ++ t.tex
      let h := render (v :: ls) p
      let h := if p.strength cs gs < 3 then "(" ++ h ++ ")" else h
      ("\\forall " ++ v ++ dom ++ "\\text{ with }" ++ h ++ ",\\ ", q)

/-- The variables of nested functions on the whole of their types, `z\mapsto (s\mapsto zs)`,
written as one function of several variables, `(z,s)\mapsto zs`: the variables with their types, the body and the
names of the locals of the body. -/
def Tm.lamVars (gs : PrintNames) : Tm → List (String × Ty) → List String → List (String × Ty) × Tm × List String
  | .lam t .tt b, vs, ls => let v := gs.var ls.length; b.lamVars gs (vs ++ [(v, t)]) (v :: ls)
  | b, vs, ls => (vs, b, ls)

partial def Tm.texCore (cs gs : PrintNames) (ls : List String) (t : Tm) : String :=
  let text := fun (t : Tm) => t.texCore cs gs ls
  match t with
  | .glob _ | .globAt .. | .const _ | .constAt .. => headed t
  | .loc i => ls.getD i s!"v_{i}"
  | .prim p => primTex p
  | .app (.app (.app (.prim .finSum) a) b) f =>
    let v := gs.var ls.length
    "\\sum_{" ++ v ++ "=" ++ text a ++ "}^{" ++ text b ++ "}" ++ cwrap 7 f.lamBody (v :: ls)
  | .app (.app (.app (.prim .finProd) a) b) f =>
    let v := gs.var ls.length
    "\\prod_{" ++ v ++ "=" ++ text a ++ "}^{" ++ text b ++ "}" ++ cwrap 7 f.lamBody (v :: ls)
  -- a sum (product) over the elements of a finite set; a set that is written out, as `\{u : φ\}`
  | .app (.app (.prim .sumOn) s) f =>
    let v := gs.var ls.length
    "\\sum_{" ++ v ++ "\\in " ++ indexSet s ++ "}" ++ cwrap 7 f.lamBody (v :: ls)
  | .app (.app (.prim .prodOn) s) f =>
    let v := gs.var ls.length
    "\\prod_{" ++ v ++ "\\in " ++ indexSet s ++ "}" ++ cwrap 7 f.lamBody (v :: ls)
  | .app (.app (.prim .series) a) f =>
    let v := gs.var ls.length
    "\\sum_{" ++ v ++ "=" ++ text a ++ "}^{\\infty}" ++ cwrap 7 f.lamBody (v :: ls)
  | .app (.app (.prim .seriesConv) a) f =>
    let v := gs.var ls.length
    "\\sum_{" ++ v ++ "=" ++ text a ++ "}^{\\infty}" ++ cwrap 7 f.lamBody (v :: ls) ++ "\\text{ converges}"
  | .app (.app (.app (.prim .limAt) a) D) f => limit D (some a) f
  | .app (.app (.app (.prim .limAtConv) a) D) f => limit D (some a) f ++ "\\text{ exists}"
  | .app (.app (.prim .limTop) D) f => limit D none f
  | .app (.app (.prim .limTopConv) D) f => limit D none f ++ "\\text{ exists}"
  -- for almost every real number
  | .app (.prim .ae) (.lam t _ b) => let v := gs.var ls.length
    "\\text{for almost every }" ++ v ++ "\\in " ++ t.tex ++ ",\\ " ++ b.texCore cs gs (v :: ls)
  | .app (.prim .factorial) x =>
    if shadowed "#!" then "\\operatorname{factorial}(" ++ arg x ++ ")" else
    let s := text x
    (if tight x s && !s.endsWith "!" then s else "(" ++ s ++ ")") ++ "!"
  | .app (.app (.prim .binom) x) y =>
    (if shadowed "\\binom{#1}{#2}" then "\\operatorname{binom}(" ++ text x ++ "," ++ text y ++ ")" else "\\binom{" ++ text x ++ "}{" ++ text y ++ "}")
  | .app (.app (.prim .zpow) x) y => "{" ++ base x ++ "}^{" ++ text y ++ "}"
  | .app (.prim .isInt) x => wrap 1 x ++ "\\in " ++ gs.numbers .isInt
  | .app (.prim .isNat) x => wrap 1 x ++ "\\in " ++ gs.numbers .isNat
  | .app (.prim .floor) x => if shadowed "\\lfloor #\\rfloor" then "\\operatorname{floor}(" ++ arg x ++ ")" else "\\lfloor " ++ text x ++ "\\rfloor"
  | .app (.prim .ceil) x => if shadowed "\\lceil #\\rceil" then "\\operatorname{ceil}(" ++ arg x ++ ")" else "\\lceil " ++ text x ++ "\\rceil"
  | .app (.app (.prim .rpow) x) y => "{" ++ base x ++ "}^{" ++ text y ++ "}"
  | .app (.app (.prim .min) x) y => "\\min\\{" ++ text x ++ "," ++ text y ++ "\\}"
  | .app (.app (.prim .max) x) y => "\\max\\{" ++ text x ++ "," ++ text y ++ "\\}"
  | .app (.app (.app (.app (.prim .hasDerivWithin) f) s) x) d =>
      "(" ++ arg f ++ ")'(" ++ text x ++ ")=" ++ wrap 1 d ++ "\\text{ within }" ++ text s
  -- a property of a function on a domain: `continuous(f) on {x : …}`
  | .app (.app (.prim .continuousOn) f) (.lam ty d body) => onDomain .continuousOn f (.lam ty d body)
  | .app (.app (.prim .concaveOn) f) (.lam ty d body) => onDomain .concaveOn f (.lam ty d body)
  | .app (.app (.prim .strictMonoOn) f) (.lam ty d body) => onDomain .strictMonoOn f (.lam ty d body)
  | .app (.app (.prim (.fnProp k)) f) (.lam ty d body) => onDomain (.fnProp k) f (.lam ty d body)
  -- an integral over a ray or the line: over the set of its variable
  | .app (.app (.prim .integralOn) s) f =>
      let v := gs.var ls.length
      let ends : Option (String × String) := match s with
        | .lam _ _ .tt => some ("-\\infty", "\\infty")
        | .lam _ _ (.le (.loc 0) c) => if Compile.occursLoc 0 c then none else some ("-\\infty", c.texCore cs gs (v :: ls))
        | .lam _ _ (.le a (.loc 0)) => if Compile.occursLoc 0 a then none else some (a.texCore cs gs (v :: ls), "\\infty")
        | _ => none
      (match ends, s with
        | some (a, b), _ => "\\int_{" ++ a ++ "}^{" ++ b ++ "}"
        | none, .lam _ _ cond => "\\int_{\\{" ++ v ++ ":" ++ cond.texCore cs gs (v :: ls) ++ "\\}}"
        | none, s => "\\int_{" ++ text s ++ "}") ++
        f.lamBody.texCore cs gs (v :: ls) ++ "\\,d" ++ v
  | .app (.app (.app (.prim .intervalIntegral) a) b) f =>
      let v := gs.var ls.length
      "\\int_{" ++ text a ++ "}^{" ++ text b ++ "}" ++ f.lamBody.texCore cs gs (v :: ls) ++ "\\,d" ++ v
  | .app f x =>
    match t.spine with
    -- a function applied to arguments: its body at them (the names of the variables that it binds are passed over)
    | (.lam .., _) => let (b, k) := t.betaSpine; b.texCore cs gs (ls ++ List.replicate k "")
    | (.const _, _) | (.constAt .., _) | (.glob _, _) | (.globAt .., _) => headed t
    -- a function of several variables: `f(x,y)` (definedness guards are not shown)
    | (.loc i, args) => ls.getD i "?" ++ inParens args
    -- a partial derivative of multi-index order at a point: `\partial^{(i,j)}f(x,y)`
    | (.the _ (.app (.app (.prim (.partialMulti n)) F) (.loc 0)), args) =>
      if Compile.occursLoc 0 F then applied f x else
      let v := gs.var ls.length
      let g := F.texCore cs gs (v :: ls)
      if n < args.length then "\\partial^{(" ++ ",".intercalate ((args.take n).map text) ++ ")}" ++ g ++ inParens (args.drop n)
      else "\\partial^{\\bullet}" ++ g ++ String.join (args.map fun a => "(" ++ arg a ++ ")")
    | (h, args) =>
      -- (a guard inside: the application without it)
      let t' := args.foldl Tm.app h
      if t' != t then text t' else applied f x
  -- a function on the whole of its type, of one or several variables: `(z,s)\mapsto zs` (`Tm.lamVars`)
  | .lam ty .tt b =>
    match t.wholeTypes with
    | some ts => typesTex ts
    | none =>
      let v := gs.var ls.length
      let (vs, body, ls') := b.lamVars gs [(v, ty)] (v :: ls)
      -- (the type of a variable, where neither the body shows it nor the variable is a number)
      let shown := vs.zipIdx.map fun ((v, ty), j) =>
        if ty == .real || body.showsType gs (vs.length - 1 - j) then v else v ++ "\\in " ++ ty.tex
      let one := vs.length == 1 && !(ty matches .fn .. && shown != [v])
      "(" ++ (if one then ",".intercalate shown else "(" ++ ",".intercalate shown ++ ")") ++ "\\mapsto " ++
        body.texCore cs gs ls' ++ ")"
  -- (on a part of its type: the type and the condition)
  | .lam t d b =>
    let v := gs.var ls.length
    "(" ++ v ++ "\\in " ++ t.tex ++ "\\,[" ++ d.texCore cs gs (v :: ls) ++ "]" ++ "\\mapsto " ++ b.texCore cs gs (v :: ls) ++ ")"
  | .num n => toString n
  | .add x y => summand x ++ "+" ++ wrapR 7 y
  | .sub x y => summand x ++ "-" ++ wrapR 7 y
  | .mul x y => times (left x) (wrapR 9 y)
  | .div x y => "\\frac{" ++ text x ++ "}{" ++ text y ++ "}"
  | .neg x => "-" ++ wrapR 9 x
  | .abs x => "\\lvert " ++ text x ++ "\\rvert"
  | .powNat x n =>
    -- (the braces of a sum are around its parentheses)
    let inner := match x with
      | .guard .. => x.strength cs gs < 7
      | .app .. => match x.spine with | (.const _, _) | (.constAt .., _) => false | _ => true
      | _ => true
    power x (toString n) inner
  | .cases c v r => "\\begin{cases}" ++ text v ++ "&" ++ text c ++ "\\\\" ++
      (cases r) ++ "\\end{cases}"
  | .undef _ => "\\bot"
  | .eq x y => wrap 1 x ++ "=" ++ wrap 1 y
  | .lt x y => wrap 1 x ++ "<" ++ wrap 1 y
  | .le x y => wrap 1 x ++ "\\le " ++ wrap 1 y
  | .tt => "\\top"
  -- a finite set: it has a number of elements (the condition of a sum over its elements)
  | .ex .real (.app (.app (.prim .cardIs) s) (.loc 0)) =>
    if Compile.occursLoc 0 s then thereIs .real (.app (.app (.prim .cardIs) s) (.loc 0)) else
    (match s with
      | .lam _ _ b => let u := gs.var (ls.length + 1); "\\#\\{" ++ u ++ " : " ++ b.texCore cs gs (u :: "" :: ls) ++ "\\}"
      | _ => "\\#" ++ (let x := s.texCore cs gs ("" :: ls); if s.strength cs gs < 10 then "(" ++ x ++ ")" else x)) ++ "<\\infty"
  -- an infinite set: it has no number of elements
  | .not (.ex .real (.app (.app (.prim .cardIs) (.lam t d b)) (.loc 0))) =>
    if Compile.occursLoc 1 b then "\\neg (" ++ thereIs .real (.app (.app (.prim .cardIs) (.lam t d b)) (.loc 0)) ++ ")" else
    let v := gs.var (ls.length + 1)
    "\\#\\{" ++ v ++ " : " ++ b.texCore cs gs (v :: "" :: ls) ++ "\\}=\\infty"
  | .not .tt => "\\bot"
  | .not p => "\\neg " ++ wrap 10 p
  | .and p q => wrap 5 p ++ "\\land " ++ wrap 4 q
  -- (`(A\land B)\lor C`, `A\Leftrightarrow (B\Rightarrow C)`: the parentheses say how the reading groups them)
  | .or p q => wrap 5 p ++ "\\lor " ++ (if q.unguarded matches .or .. then text q else wrap 5 q)
  | .imp p q => match q.unguarded with
    | .imp q r => text (.imp (p.andLast q) r)
    | _ => wrap 3 p ++ "\\Rightarrow " ++ wrap 2 q
  | .iff p q => wrap 3 p ++ "\\Leftrightarrow " ++ wrap 3 q
  -- a type that the article binds: a capital letter, which the types of its elements name
  | .all (.kind n) b => let v := typeName (gs.var ls.length)
    "\\forall " ++ v ++ "\\in \\mathrm{Type},\\ " ++ (b.texCore cs gs (v :: ls)).replace (Ty.tex (.tvar n)) v
  | .ex (.kind n) b => let v := typeName (gs.var ls.length)
    "\\exists " ++ v ++ "\\in \\mathrm{Type},\\ " ++ (b.texCore cs gs (v :: ls)).replace (Ty.tex (.tvar n)) v
  -- an equality of functions, `∀s, y(s)=f(s)`: `y=f` (`Tm.pointwiseEq`)
  | .all ty b => match t.pointwiseEq cs gs with
    | some (k, f, g) =>
      let ls' := List.replicate k "?" ++ ls
      f.texCore cs gs ls' ++ "=" ++ g.texCore cs gs ls'
    -- (a hypothesis of the variable in the head: `binderHead`)
    | none =>
      let v := gs.var ls.length
      let (h, body) := binderHead cs gs ls (fun ls' u => u.texCore cs gs ls') ty b
      h ++ body.texCore cs gs (v :: ls)
  | .ex t b => thereIs t b
  | .numAt n _ => toString n
  -- a structure of a class on a type: `\operatorname{Group}(G)`
  | .inst c => c.tex
  | .guard _ e => text e
  -- the least upper (greatest lower) bound of a set, as `\sup` and `\inf` compile
  | .the .real (.and (.all .real (.imp p (.le (.loc 0) (.loc 1))))
      (.all .real (.imp (.all .real (.imp q (.le (.loc 0) (.loc 1)))) (.le (.loc 1) (.loc 0))))) =>
    let v := gs.var ls.length
    if !sameSet p q then described t else
    "\\sup\\{" ++ v ++ "\\in \\mathbb{R} : " ++ p.texCore cs gs (v :: "\\_" :: ls) ++ "\\}"
  | .the .real (.and (.all .real (.imp p (.le (.loc 1) (.loc 0))))
      (.all .real (.imp (.all .real (.imp q (.le (.loc 1) (.loc 0)))) (.le (.loc 0) (.loc 1))))) =>
    let v := gs.var ls.length
    if !sameSet p q then described t else
    "\\inf\\{" ++ v ++ "\\in \\mathbb{R} : " ++ p.texCore cs gs (v :: "\\_" :: ls) ++ "\\}"
  -- a (partial) derivative: `\frac{d}{ds} f(s,y)|_{s=x}`
  | .the .real (.app (.app (.app (.app (.prim .hasDerivWithin) (.lam _ _ body)) (.lam _ _ .tt)) x) (.loc 0)) =>
    if Compile.occursLoc 1 body || Compile.occursLoc 0 x then described t else
    let z := gs.var ls.length
    let v := gs.var (ls.length + 1)
    "\\tfrac{\\mathrm{d}}{\\mathrm{d}" ++ v ++ "}" ++ derived body (v :: z :: ls) ++
      "\\big|_{" ++ v ++ "=" ++ x.texCore cs gs (z :: ls) ++ "}"
  -- the partial derivatives of every order of `f`
  | .the _ (.app (.app (.prim (.partialMulti _)) f) (.loc 0)) =>
    if Compile.occursLoc 0 f then described t else
    let v := gs.var ls.length
    "\\partial^{\\bullet}" ++ f.texCore cs gs (v :: ls)
  -- a norm or an integral over `ℝⁿ`
  | .the .real (.app (.app (.prim p) f) (.loc 0)) =>
    if Compile.occursLoc 0 f then described t else
    let v := gs.var ls.length
    let fs := f.texCore cs gs (v :: ls)
    match p with
    | .l2NormN _ => "\\lVert " ++ fs ++ "\\rVert_{L^2}"
    | .supNormN _ => "\\lVert " ++ fs ++ "\\rVert_{L^\\infty}"
    | .integralN n => "\\int_{\\mathbb{R}^{" ++ toString n ++ "}} " ++ fs
    -- the number of elements of a set
    | .cardIs => match f with
      | .lam _ _ b =>
        let u := gs.var (ls.length + 1)
        "\\#\\{" ++ u ++ " : " ++ b.texCore cs gs (u :: v :: ls) ++ "\\}"
      | _ => "\\#" ++ fs
    | _ => theSuch v .real ++ (Tm.app (.app (.prim p) f) (.loc 0)).texCore cs gs (v :: ls)
  -- a derivative within a domain (one-sided at an end point)
  | .the .real (.app (.app (.app (.app (.prim .hasDerivWithin) (.lam _ _ body)) dom) x) (.loc 0)) =>
    if Compile.occursLoc 1 body || Compile.occursLoc 0 dom || Compile.occursLoc 0 x then described t else
    let z := gs.var ls.length
    let v := gs.var (ls.length + 1)
    "\\tfrac{\\mathrm{d}}{\\mathrm{d}" ++ v ++ "}" ++ derived body (v :: z :: ls) ++
      "\\big|_{" ++ v ++ "=" ++ x.texCore cs gs (z :: ls) ++ "}^{" ++ (Tm.app (Tm.shift 1 0 dom) (.loc 0)).texCore cs gs (v :: z :: ls) ++ "}"
  | .the .. => described t
where
  /-- `f` applied to `x`, for a term `f` that is no name. -/
  applied (f x : Tm) : String :=
    let s := f.texCore cs gs ls
    (if f.strength cs gs < 10 || f.openEnd cs gs then "(" ++ s ++ ")" else s) ++ "(" ++ arg x ++ ")"
  /-- There is an `x` in `T` with `P(x)`, `\exists x\in T,\ P(x)`. -/
  thereIs (t : Ty) (b : Tm) : String :=
    let v := gs.var ls.length; "\\exists " ++ v ++ "\\in " ++ t.tex ++ ",\\ " ++ b.texCore cs gs (v :: ls)
  /-- The sign of a description, `\iota x\in T.\ `: in words where the article has a map `\iota`. -/
  theSuch (v : String) (t : Ty) : String :=
    if shadowed "\\iota" then "\\text{the }" ++ v ++ "\\in " ++ t.tex ++ "\\text{ with }" else "\\iota " ++ v ++ "\\in " ++ t.tex ++ ".\\ "
  /-- `the x with P(x)`, `\iota x\in T.\ P(x)`: a description that has no notation of its own, and one in which a part of the notation (the
  function of the derivative, the set whose elements are counted) mentions `x` itself. -/
  described (t : Tm) : String :=
    match t with
    | .the ty b => let v := gs.var ls.length; theSuch v ty ++ b.texCore cs gs (v :: ls)
    | _ => t.texCore cs gs ls
  /-- Whether the two conditions of a least upper bound name one set: `p` under the bound, `q` under a second one. -/
  sameSet (p q : Tm) : Bool := !Compile.occursLoc 1 p && q == Tm.shift 1 1 p
  shadowed (n : String) : Bool := gs.defines n
  /-- A word or a symbol of the language; where the article gives it a meaning of its own, `\operatorname{core.continuous}`, `\operatorname{Real.exp}`. -/
  primTex (p : Prim) : String :=
    if !shadowed p.tex then p.tex else match p with
      | .realFn _ | .pi => "\\operatorname{Real." ++ (p.tex.drop 1).toString ++ "}"
      | _ => p.tex.replace "\\operatorname{" "\\operatorname{core."
  /-- The limit of `f` at `a`, or at infinity, with the points that it is taken over (`limDomain`). -/
  limit (D : Tm) (a : Option Tm) (f : Tm) : String :=
    let v := gs.var ls.length
    "\\lim_{" ++ v ++ (match a with | some a => "\\to " ++ a.texCore cs gs ls | none => "\\to\\infty") ++
      String.join ((limDomain D a.isNone).map fun c => ",\\ " ++ cwrap 4 c (v :: ls)) ++ "}" ++ cwrap 7 f.lamBody (v :: ls)
  /-- An argument in the parentheses of an application: a function written out without
  parentheses of its own, `\operatorname{Int}(t\mapsto f(t))`. -/
  arg (t : Tm) : String := let s := t.texCore cs gs ls; if t.writtenOut cs then unparen s else s
  /-- Arguments in one pair of parentheses. -/
  inParens (args : List Tm) : String :=
    match args with
    | [] => ""
    | [x] => "(" ++ arg x ++ ")"
    | _ => "(" ++ ",".intercalate (args.map (·.texCore cs gs ls)) ++ ")"
  /-- The set of a sum, in the names of the sum: the variable of the sum has the first free letter, the elements of a set that is written out the
  second, and what its condition binds the letters after that. -/
  indexSet (s : Tm) : String :=
    if let some ts := s.wholeTypes then typesTex ts else
    match unguard s with
    | .lam _ _ b => let u := gs.var (ls.length + 1); "\\{" ++ u ++ " : " ++ b.texCore cs gs (u :: ls ++ [""]) ++ "\\}"
    | _ => s.texCore cs gs ls
  onDomain (p : Prim) (f s : Tm) : String :=
    let v := gs.var ls.length
    primTex p ++ "(" ++ arg f ++ ")\\text{ on }" ++
      (match s with
        | .lam .real _ .tt => "\\mathbb{R}"
        | _ => "\\{" ++ v ++ ":" ++ s.lamBody.texCore cs gs (v :: ls) ++ "\\}")
  /-- The function of a derivative, in the names `ls'`: a sum or a product in parentheses, since the derivative is of the whole. -/
  derived (b : Tm) (ls' : List String) : String :=
    let s := b.texCore cs gs ls'
    let p := b.strength cs gs
    let fraction := match b.betaSpine.1.unguarded with | .div .. => true | _ => false
    if (1 ≤ p && p < 10 && !fraction) || s.startsWith "\\iota" || s.startsWith "\\text{the }" then "(" ++ s ++ ")" else s
  typesTex (ts : List Ty) : String :=
    "\\times ".intercalate (ts.map fun t => if ts.length > 1 && t matches .fn .. then "(" ++ t.tex ++ ")" else t.tex)
  /-- `t` without what is not shown around it: definedness guards, and constants with an
  empty name (an element of a type as a number). -/
  unguard (t : Tm) : Tm :=
    match t with
    | .guard _ e => unguard e
    | .app (.const i) e => if (cs.name i).isEmpty then unguard e else t
    | _ => t
  /-- Whether `t` binds more loosely than `p`. (A product under a guard is one factor.) -/
  looser (p : Nat) (t : Tm) : Bool :=
    let q := t.strength cs gs
    (if t matches .guard .. && q > 6 then 10 else q) < p
  /-- `t`, parenthesized when it binds more loosely than `p`. (Each term is printed once: the text decides about its sign.) -/
  wrap (p : Nat) (t : Tm) : String :=
    let s := t.texCore cs gs ls
    if looser p t then "(" ++ s ++ ")" else s
  /-- The left operand of a sum or a difference (`Tm.endsInSum`). -/
  summand (t : Tm) : String := let s := t.texCore cs gs ls; if looser 6 t || t.endsInSum cs then "(" ++ s ++ ")" else s
  /-- The left factor of a product: one that goes on to the right, and a negative one, has parentheses. -/
  left (t : Tm) : String :=
    let s := t.texCore cs gs ls
    if t.openEnd cs gs || s.startsWith "-" || looser 8 t then "(" ++ s ++ ")" else s
  /-- Two factors, `x\,y`, with a sign between two numerals: `10\cdot 500`. -/
  times (s r : String) : String := s ++ (if endsInDigit s && r.toList.head?.any Char.isDigit then "\\cdot " else "\\,") ++ r
  /-- The right operand of a sum, a difference or a product: a negative term is put in
  parentheses, so that `x\,(-y)` is not printed as `x\,-y`, which reads as a difference. -/
  wrapR (p : Nat) (t : Tm) : String :=
    let s := t.texCore cs gs ls
    if s.startsWith "-" || looser p t then "(" ++ s ++ ")" else s
  /-- `t` in the names `ls'`, in parentheses if it binds less than `p`. -/
  cwrap (p : Nat) (t : Tm) (ls' : List String) : String :=
    let s := t.texCore cs gs ls'
    if t.strength cs gs < p then "(" ++ s ++ ")" else s
  /-- `t` as the base of a power, and in front of `!`: in parentheses unless it is one sign. `(\sum_{k=1}^{n}k)^{2}` is not
  `\sum_{k=1}^{n}k^{2}`, and `(x^{2})^{3}` is not `x^{23}`. -/
  tight (t : Tm) (s : String) : Bool :=
    t.strength cs gs ≥ 10 && !t.openEnd cs gs && !t.isIntegral cs && !(endScripts s).contains '^'
  base (t : Tm) : String := let s := t.texCore cs gs ls; if tight t s then s else "(" ++ s ++ ")"
  /-- A power. `inner`: the parentheses of the base stand in its braces. -/
  power (x : Tm) (e : String) (inner : Bool) : String :=
    let s := x.texCore cs gs ls
    if tight x s then "{" ++ s ++ "}^{" ++ e ++ "}"
    else if inner then "{(" ++ s ++ ")}^{" ++ e ++ "}" else "(" ++ s ++ ")^{" ++ e ++ "}"
  cases (t : Tm) : String :=
    match t with
    | .cases c v r => v.texCore cs gs ls ++ "&" ++ c.texCore cs gs ls ++ "\\\\" ++ cases r
    | .undef _ => ""
    -- (the value elsewhere)
    | r => r.texCore cs gs ls ++ "&\\text{otherwise}"
  printed (t : Tm) : PrintedArg :=
    { text := t.texCore cs gs ls, strength := t.strength cs gs, openEnd := t.openEnd cs gs, function := t.writtenOut cs }
  /-- A constant or a definition, alone or applied to arguments. -/
  headed (t : Tm) : String :=
    match t.spine with
    | (.const i, args) => constTex (.const i) i [] args
    | (.constAt i tys, args) => constTex (.constAt i tys) i tys args
    | (.glob i, args) => globTex i [] args
    | (.globAt i σ, args) => globTex i σ args
    | (h, _) => h.texCore cs gs ls
  /-- `s` with the types that its arguments do not show, as a subscript. -/
  withTypes (s : String) (tys : List Ty) : String :=
    if tys.isEmpty then s else
    (if (endScripts s).contains '_' then "{" ++ s ++ "}" else s) ++ "_{" ++ ",".intercalate (tys.map Ty.tex) ++ "}"
  /-- `s` applied to the arguments that have no place in its name. `loose`: it is an operation, and has parentheses, `(y+z)(s)`. -/
  behind (s : String) (loose : Bool) (rest : List Tm) : String :=
    if rest.isEmpty then s else (if loose then "(" ++ s ++ ")" else s) ++ String.join (rest.map fun a => "(" ++ arg a ++ ")")
  -- a constant of the vocabulary named by an operator (a method of a type: `+` on the
  -- complex numbers) is written as that operator: `+`, `-`, `\cdot`, `/` between its
  -- arguments, `^` as a power, `\sum` and `\prod` as sums; an empty name is its argument (a real number
  -- as an element of the type)
  constTex (h : Tm) (i : Nat) (tys : List Ty) (args : List Tm) : String :=
    let text := fun (t : Tm) => t.texCore cs gs ls
    let n := cs.name i
    let own := cs.own i
    -- the right operand of an operation
    let right := fun (p : Nat) (y : Tm) =>
      let s := text y
      if s.startsWith "-" || y.strength cs gs < p then "(" ++ s ++ ")" else s
    match n, args with
    | "\\sum", a :: b :: f :: rest | "\\prod", a :: b :: f :: rest =>
      let v := gs.var ls.length
      behind (n ++ "_{" ++ v ++ "=" ++ text a ++ "}^{" ++ text b ++ "}" ++ cwrap 7 f.lamBody (v :: ls)) true rest
    | "+", x :: y :: rest => behind (summand x ++ "+" ++ right 7 y) true rest
    | "\\cdot", x :: y :: rest =>
      let s := text x
      behind (times (if x.openEnd cs gs || s.startsWith "-" || x.strength cs gs < 8 then "(" ++ s ++ ")" else s) (right 9 y)) true rest
    | "/", x :: y :: rest => behind ("\\frac{" ++ text x ++ "}{" ++ text y ++ "}") true rest
    | "^", x :: y :: rest =>
      let inner := match x.spine with | (.const _, _) | (.constAt .., _) => false | _ => true
      behind (power x (text y) inner) false rest
    | "", x :: rest => behind (text x) (x.strength cs gs < 10 || x.openEnd cs gs) rest
    | _, _ =>
    if n == "-" && own == 2 && args.length ≥ 2 then
      match args with
      | x :: y :: rest => behind (summand x ++ "-" ++ right 7 y) true rest
      | _ => n
    else if n == "-" && own == 1 && args.length ≥ 1 then
      match args with
      | x :: rest => behind ("-" ++ right 9 x) true rest
      | _ => n
    else
    -- an integral of the vocabulary (`\int_0^1`), of a function: over its variable; or
    -- against a distribution function (`\int_{[0,1]^2}`), of a function of two points
    let integral : Option String := if !n.startsWith "\\int" then none else match args with
      | [f] =>
        let v := gs.var ls.length
        some (n ++ " " ++ cwrap 7 f.lamBody (v :: ls) ++ "\\,d" ++ v)
      | [x, f] =>
        let u := gs.var ls.length
        let v := gs.var (ls.length + 1)
        some (n ++ " " ++ cwrap 7 f.lamBody.lamBody (v :: u :: ls) ++ "\\,\\mathrm{d}" ++ cwrap 10 x ls ++ "(" ++ u ++ "," ++ v ++ ")")
      | _ => none
    if let some s := integral then s else
    -- a sum or a product of the vocabulary over the elements of a set (`\sum_{#1}#2`), of a
    -- function: over its variable, `\sum_{v\in A}f(v)`
    let over : Option String := match args with
      | [x, f] =>
        if n == "\\sum_{#1}#2" || n == "\\prod_{#1}#2" then
          let v := gs.var ls.length
          some (fillName (nameParts n) #[{ text := v ++ "\\in " ++ indexSet x }, { text := cwrap 7 f.lamBody (v :: ls) }])
        else none
      | _ => none
    if let some s := over then s else
    -- (a numeral as an element of a type is written alone)
    if n.startsWith "\\langle #\\rangle" && args.length == 1 && args.all Tm.isNumeral then String.join (args.map text)
    -- (an operation without all of its arguments is a function of the others)
    else if args.length < own then
      match (args.foldl Tm.app h).withMissing ((cs.type i).instPars tys) args.length (own - args.length) with
      | some f => f.texCore cs gs ls
      | none => fillName (nameParts n) (args.map printed).toArray
    else if args.isEmpty then
      n ++ (if tys.isEmpty then "" else "(" ++ ",".intercalate (tys.map Ty.tex) ++ ")")
    else
      let hidden := hiddenTypes cs i tys args.length
      if own == 0 then behind (withTypes n hidden) false args else
      let ps := nameParts n
      let now := args.take own
      let s := fillName ps (now.map printed).toArray
      let loose := nameStrength ps < 10 || (now.foldl Tm.app h).openEnd cs gs
      if hidden.isEmpty then behind s loose (args.drop own)
      else behind (withTypes (if loose then "(" ++ s ++ ")" else s) hidden) false (args.drop own)
  /-- A definition of the article: its arguments in the places of its name (the subscripts of a family, `S_{s}(u,v)`), and the others in one pair
  of parentheses. -/
  globTex (i : Nat) (σ : List (Nat × Ty)) (args : List Tm) : String :=
    let n := gs.name i
    let own := gs.own i
    if args.isEmpty && own == 0 then n ++ (if σ.isEmpty then "" else "(" ++ ", ".intercalate (σ.map fun e => e.2.tex) ++ ")") else
    let ps := nameParts n
    let hidden := hiddenArticleTypes gs i σ args.length
    let s := if own == 0 then n else fillName ps ((args.take own).map printed).toArray
    let loose := own > 0 && (nameStrength ps < 10 || (nameEnd ps).1)
    let rest := args.drop own
    let s := if loose && !(rest.isEmpty && hidden.isEmpty) then "(" ++ s ++ ")" else s
    withTypes s hidden ++ inParens rest

/-- The reading of a whole statement: its binders and hypotheses, the chain
`\forall x\in \mathcal{C},\ \forall y\text{ with }…,\ A\Rightarrow `, and its conclusion. A
hypothesis that ends in a binder needs no parentheses there (`A\Rightarrow \forall y,\ B`). A
conclusion that is a conjunction of several equations, and long (60 characters or more), is
written one equation to a line, after the binders and hypotheses on a line of their own
(`\begin{array}{l}`: LaTeX's `aligned` breaks on `\operatorname` with `mathtools`, and KaTeX
renders both). A function at the top (the value of a definition) keeps the types of its
variables: they are the types of the definition's arguments. -/
partial def Tm.texTop (cs gs : PrintNames) (ls : List String) (t : Tm) : String :=
  chain ls "" [] false t
where
  chain (ls : List String) (pre : String) (reps : List (String × String)) (afterImp : Bool) :
      Tm → String
    -- (a type that the article binds: its name stands for the types of its elements)
    | .all (.kind n) b =>
      let v := typeName (gs.var ls.length)
      chain (v :: ls) (pre ++ "\\forall " ++ v ++ "\\in \\mathrm{Type},\\ ") ((Ty.tex (.tvar n), v) :: reps) false b
    | .all t b =>
      if ((Tm.all t b).pointwiseEq cs gs).isSome then finish ls pre reps afterImp (.all t b) else
      let v := gs.var ls.length
      let (h, body) := binderHead cs gs ls (fun ls' u => u.texCore cs gs ls') t b
      chain (v :: ls) (pre ++ h) reps false body
    | .imp p q =>
      if let .imp q r := q.unguarded then chain ls pre reps afterImp (.imp (p.andLast q) r) else
      let h := p.texCore cs gs ls
      chain ls (pre ++ (if p.strength cs gs < 3 then "(" ++ h ++ ")" else h) ++ "\\Rightarrow ") reps true q
    | .lam t d b =>
      if !pre.isEmpty || (Tm.lam t d b).wholeTypes.isSome then finish ls pre reps afterImp (.lam t d b) else
      let v := gs.var ls.length
      let dom := match d with | .tt => "" | d => "\\,[" ++ d.texCore cs gs (v :: ls) ++ "]"
      "(" ++ v ++ "\\in " ++ t.tex ++ dom ++ "\\mapsto " ++ Tm.texTop cs gs (v :: ls) b ++ ")"
    | t => finish ls pre reps afterImp t
  finish (ls : List String) (pre : String) (reps : List (String × String)) (afterImp : Bool) (t : Tm) :
      String :=
    let eqs := t.conjuncts
    let lines := eqs.map (·.texCore cs gs ls)
    let several := eqs.length ≥ 2 && eqs.all (fun e => match e with | .eq .. => true | _ => false) &&
      (lines.foldl (· + ·.length) 0) ≥ 60
    let s :=
      if several then
        let ind := if pre.isEmpty then "" else "\\quad "
        "\\begin{array}{l}" ++ (if pre.isEmpty then "" else trimComma pre ++ "\\\\") ++
          "\\land\\\\".intercalate (lines.map (ind ++ ·)) ++ "\\end{array}"
      else
        let c := t.texCore cs gs ls
        pre ++ (if afterImp && t.strength cs gs < 2 then "(" ++ c ++ ")" else c)
    reps.foldl (fun s (a, b) => s.replace a b) s
  /-- The binders and hypotheses on a line of their own end with a comma. -/
  trimComma (pre : String) : String :=
    if pre.endsWith ",\\ " then (pre.dropEnd 2).toString else pre

/-- Whether a part of a term has the property `p`. -/
def Tm.anyPart (p : Tm → Bool) (t : Tm) : Bool := p t || match t with
  | .app x y | .lam _ x y | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
  | .and x y | .or x y | .imp x y | .iff x y | .guard x y => anyPart p x || anyPart p y
  | .neg x | .abs x | .powNat x _ | .not x | .all _ x | .ex _ x | .the _ x => anyPart p x
  | .cases c v r => anyPart p c || anyPart p v || anyPart p r
  | _ => false

/-- Whether a term binds a type, whose name is a capital (`typeName`). -/
def Tm.bindsType : Tm → Bool := anyPart fun t => match t with | .all (.kind _) _ | .ex (.kind _) _ => true | _ => false

/-- Whether a term has a power with an exponent in figures. -/
def Tm.hasPower : Tm → Bool := anyPart fun t => match t with | .powNat .. => true | _ => false

/-- The term without what says nothing: the condition `\top` beside another one or in front of a statement, and the exponent 1. -/
def Tm.plain : Tm → Tm
  | .and p q => match p.plain, q.plain with
    | p, q => if holds q 0 then p else if holds p 0 then q else .and p q
  | .imp p q => match p.plain with
    | p => if holds p 0 then q.plain else .imp p q.plain
  | .powNat x n => if n == 1 then x.plain else .powNat x.plain n
  | .app f x => if holds (.app f x) 0 then .tt else .app f.plain x.plain
  | .lam t d b => .lam t d.plain b.plain
  | .add x y => .add x.plain y.plain
  | .sub x y => .sub x.plain y.plain
  | .mul x y => .mul x.plain y.plain
  | .div x y => .div x.plain y.plain
  | .neg x => .neg x.plain
  | .abs x => .abs x.plain
  | .cases c v r => .cases c.plain v.plain r.plain
  | .eq x y => .eq x.plain y.plain
  | .lt x y => .lt x.plain y.plain
  | .le x y => .le x.plain y.plain
  | .not p => .not p.plain
  | .or p q => .or p.plain q.plain
  | .iff p q => .iff p.plain q.plain
  | .all t b => .all t b.plain
  | .ex t b => .ex t b.plain
  | .the t b => .the t b.plain
  | .guard c e => match e.plain with
    | .tt => .tt
    | e => .guard c e
  | t => t
where
  /-- Whether `t`, applied to `k` arguments, says nothing: it is `\top` (an element of a type is in the set of all its elements), or
  `\top` is all that it claims (a set is a part of the set of all elements). -/
  holds : Tm → Nat → Bool
    | .app f _, k => holds f (k + 1)
    | .guard _ e, k => holds e k
    | .lam _ _ b, k + 1 => holds b k
    | .tt, 0 => true
    | .imp _ q, 0 => holds q 0
    | .all _ b, 0 => holds b 0
    | .and p q, 0 => holds p 0 && holds q 0
    | _, _ => false

/-- The constants of the vocabulary in a term, with their types. -/
def Tm.constUses : Tm → List (Nat × List Ty)
  | .const i => [(i, [])]
  | .constAt i tys => [(i, tys)]
  | .app g x => constUses g ++ constUses x
  | .lam _ d b => constUses d ++ constUses b
  | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
  | .and x y | .or x y | .imp x y | .iff x y | .guard x y => constUses x ++ constUses y
  | .neg x | .abs x | .powNat x _ | .not x => constUses x
  | .cases p v r => constUses p ++ constUses v ++ constUses r
  | .all _ b | .ex _ b | .the _ b => constUses b
  | _ => []

/-- A Lean name as a printed name (without the namespace of the library). -/
def leanTex (n : String) : String :=
  let n := if n.startsWith "Leanify.Types." then (n.drop 14).toString else if n.startsWith "Leanify." then (n.drop 8).toString else n
  "\\operatorname{" ++ n.replace "_" "\\_" ++ "}"

/-- The name of definition `i` in the readings of the article, for the list of its definitions: its symbol, or the Lean name (`PrintNames.again`). -/
def PrintNames.symbolOf (gs : PrintNames) (symbols : List String) (i : Nat) : String :=
  if gs.again.contains i then leanTex (gs.lean i) else symbols.getD i s!"g{i}"

/-- The reading of a term. Its variables have the letters that stand in no name of a definition or constant of the term (`y` for `Let $x=1$.`),
so that a letter stands for one thing; and none of them makes the name of a definition with a mark of the term: where the article defines `x^*`
and `s^2`, the conjugate `#^*` is not that of an `x`, and a square not that of an `s`. Two notions do not share a name: a constant of the
vocabulary with the name of a definition of the article, every later one of the definitions with one name (`m1`, also where the term has not
the first `m` in it), and a notion that makes the name of a definition with what it stands at (`#^*` at `q`, where the article defines `q^*`)
have their Lean names. (A notion that the article declares has none.) -/
def Tm.tex (cs gs : PrintNames) (ls : List String) (t : Tm) : String :=
  let t := t.plain
  let globs := t.globs.eraseDups
  let uses := t.constUses.eraseDups
  let consts := (uses.map (·.1)).eraseDups
  let made (n : String) : List (List String) :=
    let n := nameParts n
    if n.all fun p => match p with | .place _ => true | _ => false then [] else (gs.parts.filterMap (signsAt n)).filter (!·.isEmpty)
  let clash (n : String) (is : Tm → Bool) : Bool := (made n).any fun l => t.anyPart fun s =>
    let (f, as) := s.spine
    is f && l.all fun x => as.any fun a => x == match a.spine.1 with
      | .glob i | .globAt i _ => gs.name i
      | .const i | .constAt i _ => cs.name i
      | .num n | .numAt n _ => toString n
      | _ => ""
  let twice := globs.filter fun i => gs.again.contains i || (globs.any fun j => j < i && gs.name j == gs.name i) ||
    clash (gs.name i) fun f => match f with | .glob j | .globAt j _ => j == i | _ => false
  let taken := consts.filter fun i => !(cs.lean i).isEmpty && !(cs.lean i).startsWith "@" && (gs.keys.contains (nameKey (cs.name i)) ||
    clash (cs.name i) fun f => match f with | .const j | .constAt j _ => j == i | _ => false)
  let rename (N : PrintNames) (is : List Nat) : PrintNames :=
    if is.isEmpty then N else { N with name := fun i => if is.contains i then leanTex (N.lean i) else N.name i }
  let several := consts.filter fun i => (uses.filter (·.1 == i)).length > 1
  let cs := { rename cs taken with several }
  let types := t.bindsType
  let names := globs.map gs.name ++ consts.map cs.name
  let formed := ((if t.hasPower then ["#1^{#2}"] else []) ++ names).flatMap made |>.filter (·.all fun x => !x.startsWith "\\" || names.contains x)
  let letters := (names.flatMap (nameLetters ∘ nameParts) ++ formed.flatten ++ (if types then [] else gs.letters)).eraseDups
  let free (v : String) : Bool := !letters.contains v && !(types && letters.contains (typeName v))
  let gs := { rename gs twice with
    vars := varNames.filter free, more := (["v", "u", "r", "h"].find? (!letters.contains ·)).getD "v" }
  let s := t.texTop cs gs ls
  -- (a type of the text that the term does not bind, in a definition)
  if gs.letters.isEmpty then s else gs.letters.zipIdx.foldl (fun s (l, n) => s.replace (Ty.tex (.tvar n)) l) s

/-- The structures that are made with a type: a type of them has the types that it is made of in it. -/
def madeTypes : List String :=
  ["Leanify.Types.Pairs", "Leanify.Types.UOppositeOf", "Leanify.Types.MNTensorOf", "Leanify.Types.VZFunctorCatOf", "Leanify.Types.VZProdCatOf"]

/-- The constants of the vocabulary as the readings print them. -/
def Vocab.printNames (V : Vocab) : PrintNames :=
  let names := (V.constNames.map Codes.toString).toArray
  let types := V.consts.toArray
  let leans := V.constLean.toArray
  { name := fun i => names.getD i s!"c_{i}", type := fun i => types.getD i .prop, needs := V.needs
    lean := fun i => Codes.toString (leans.getD i [])
    made := V.tycons.zipIdx.filterMap fun (c, k) => if madeTypes.contains (Codes.toString c.lean) then some k else none }

/-- The numbers behind a mark in a reading (`\mathsf{C}_{12}`), each once. -/
def numbersAfter (mark s : String) : List Nat :=
  (((s.splitOn mark).drop 1).filterMap fun r => (r.takeWhile Char.isDigit).toString.toNat?).eraseDups

/-- `Vocab.texTypes`, which looks for every type and class of the vocabulary (16,000 with the field `types`), for those alone that the reading names. -/
def Vocab.namedTypes (V : Vocab) (s : String) : String :=
  let s := (numbersAfter "\\mathsf{T}_{" s).foldl (fun s k => match V.types[k]? with
    | some n => s.replace s!"\\mathsf\{T}_\{{k}}" (Codes.toString n)
    | none => s) s
  (numbersAfter "\\mathsf{C}_{" s).foldl (fun s k => match V.tycons[k]? with
    | some c => s.replace s!"\\mathsf\{C}_\{{k}}" ("\\operatorname{" ++
        (let n := Codes.toString c.lean; if n.startsWith "Leanify.Types." then (n.drop 14).toString else n) ++ "}")
    | none => s) s

/-- The reading of definition `i` of the article, with the classes that it asks of the types of the text:
`(x\in G\mapsto …)\text{ with }\operatorname{Group}(G)`. -/
def Vocab.definitionTex (V : Vocab) (cs gs : PrintNames) (i : Nat) (v : Tm) : String :=
  let needs := (V.globNeeds.lookup i).getD []
  V.namedTypes (v.tex cs gs [] ++ if needs.isEmpty then "" else
    "\\text{ with }" ++ "\\land ".intercalate (needs.map fun c => (Tm.inst c).tex cs gs []))

/-- A phrase as text: words separated by spaces, hyphens joined (`left-tail`). -/
def phraseText (ws : List Codes) : String :=
  let parts := ws.map Codes.toString
  (parts.zip ((none :: parts.map some).take parts.length)).foldl (fun acc (w, prev) =>
    if acc.isEmpty || w == "-" || prev == some "-" || w == "/" || prev == some "/" then acc ++ w else acc ++ " " ++ w) ""

/-- The abbreviation among the names of a definition (`LTD`, beside
`left-tail decreasing`): one short word, next to a name of several words. Words are
read in lower case, so it is set in capitals. -/
def abbreviation? (named : List (List Codes)) : Option String :=
  if named.any (·.length ≥ 2) then
    named.findSome? fun ws => match ws with
      | [w] => let s := Codes.toString w
        if s.length ≤ 6 then some (s.map Char.toUpper) else none
      | _ => none
  else none

/-- The notations of the language that an article may define for itself (`We write $\lfloor x\rfloor$ for …`), by the key of the definition. -/
def notationKeys : List (String × String) :=
  [("@floor", "\\lfloor #\\rfloor"), ("@ceil", "\\lceil #\\rceil"), ("@factorial", "#!"), ("@binom", "\\binom{#1}{#2}"),
   ("@norm", "\\lVert #\\rVert"), ("@inner", "\\langle #1,#2\\rangle"), ("@expect", "\\mathbb{E}[#]"), ("@card", "\\lvert #\\rvert"),
   ("@bracket", "[#1,#2]")]

/-- The accents that an article may define (`\widehat C` for every copula `C`): the key of the definition is the command alone. -/
def accents : List String :=
  ["\\widehat", "\\hat", "\\widetilde", "\\tilde", "\\overline", "\\bar", "\\underline", "\\vec", "\\dot", "\\ddot", "\\check", "\\breve",
   "\\mathring"]

/-- A symbol with braces around each index and exponent of more than one sign, `x_{12}` and `T_{\mathrm{max}}`: its key is `x_12`, `T_max`. -/
partial def bracedScripts (key : String) : String := String.ofList (go key.toList)
where
  go (cs : List Char) : List Char :=
    match cs with
    | [] => []
    | c :: r =>
      if c != '_' && c != '^' then c :: go r else
      let body := r.takeWhile fun d => !['_', '^', '\'', '{', '}', '(', ')', ','].contains d
      let rest := go (r.drop body.length)
      let command := body.head? == some '\\' && (body.drop 1).all Char.isAlpha
      if body.length ≤ 1 || command then c :: body ++ rest
      else if body.all Char.isAlpha then c :: "{\\mathrm{".toList ++ body ++ "}}".toList ++ rest
      else c :: '{' :: body ++ '}' :: rest

/-- The symbol of each definition as the text writes it, with places for the arguments that stand in the symbol itself (`NamePart`): the
subscripts of a family, `C_{#1,#2}`, a letter under an accent, `\widehat{#}`, or with a mark, `{#}^\top`, and the arguments of a notation,
`\deg_{#2}(#1)`. A definition named by a phrase has its abbreviation (`\operatorname{LTD}`), its word, or its phrase set as text. Where the article defines a word for
objects of two types (`small`, of a number and of a set), the second definition has its Lean name (`small1`, `defName`). -/
def Doc.placedNames (d : Doc) : List String :=
  let clean (w : Codes) : String := String.ofList (((Codes.toString w).replace "*" "Star").toList.filter Char.isAlphanum)
  let leanName (i : Nat) : String := match ((d.names.find? (·.2 == i)).map (·.1)).getD [] with
    | w :: ws => String.join (clean w :: ws.map fun w => (clean w).capitalize) ++ toString i
    | [] => s!"def{i}"
  let twice (ns : List String) : List String := ns.zipIdx.map fun (n, i) =>
    let isWord (j : Nat) : Bool := (d.globs[j]?).any (·.key.isEmpty)
    if isWord i && (ns.take i).zipIdx.any (fun (m, j) => m == n && isWord j) then "\\operatorname{" ++ leanName i ++ "}" else n
  twice <| d.globs.zipIdx.map fun (g, i) =>
    let k := Codes.toString g.key
    if k.isEmpty then
      let named := (d.names.filter (·.2 == i)).map (·.1)
      match abbreviation? named, named.head? with
      | some a, _ => "\\operatorname{" ++ a ++ "}"
      | none, some [w] => "\\operatorname{" ++ Codes.toString w ++ "}"
      | none, some ws => "\\text{" ++ phraseText ws ++ "}"
      | none, none => s!"\\mathrm\{op}_\{{i}}"
    else if let some n := d.notations.lookup i then Codes.toString n
    else if let some n := notationKeys.lookup k then n
    else if k.contains '@' then "\\operatorname{" ++ String.ofList (k.toList.filter Char.isAlphanum) ++ "}"
    else if g.family then
      let n := max g.indices 1
      let places := if n == 1 then "{#}" else "{" ++ ",".intercalate ((List.range n).map fun j => "#" ++ toString (j + 1)) ++ "}"
      -- (`\gamma^T` for every `T` has the key `\gamma^`, and `R_q'` the key `R^'`)
      if k.endsWith "^" then bracedScripts (k.dropEnd 1).toString ++ "^" ++ places else bracedScripts (k.replace "^'" "'") ++ "_" ++ places
    else if k.startsWith "^" then "{#}" ++ bracedScripts k
    else if accents.contains k then k ++ "{#}"
    else bracedScripts (k.replace "^'" "'")

/-- The symbol of each definition for the messages and the reports: with `\cdot` in its places. -/
def Doc.globNames (d : Doc) : List String :=
  d.placedNames.map fun n => if n.contains '#' then fillName (nameParts n) #[] else n

/-- A Lean-identifier name for a definition: from the phrase that introduced it
(`the transpose of $C$` gives `transpose`, the class of `bivariate copulas`
gives `copulas`), or else from its symbol (`\nu` gives `nu`). -/
def defNameRaw (d : Doc) (i : Nat) : String :=
  let g := (d.globs[i]?).getD default
  let key := Codes.toString g.key
  let clean (s : String) : String := String.ofList ((s.replace "*" "Star").toList.filter Char.isAlphanum)
  let phrase := (d.names.find? (·.2 == i)).map (·.1.map (fun w => clean (Codes.toString w)))
  let camel (ps : List String) : String := match ps with
    | [] => s!"def{i}"
    | p :: ps => String.join (p :: ps.map String.capitalize)
  if key.isEmpty then (phrase.map camel).getD s!"def{i}"
  -- (`x^+`, `x^-` of the article)
  else if phrase.isNone && key == "^+" then "plus" else if phrase.isNone && key == "^-" then "minus"
  else if key.startsWith "^" || key == "\\widehat" || key == "\\hat" || key == "\\overline" then
    match phrase with
    -- (not a word that only joins the name: `the reflections of $C$ in the first and in the
    -- second argument`)
    | some (w :: _) => if ["in", "of", "the", "and", "to", "for", "at", "on", "with", "by"].contains w then clean key else w
    | _ => clean key
  -- a decorated symbol: `\overline{\rho}` is `rhoBar`
  else if key.startsWith "\\overline{" || key.startsWith "\\bar{" then
    clean ((key.dropWhile (· != '{')).toString) ++ "Bar"
  else if key.startsWith "\\tilde{" then clean ((key.dropWhile (· != '{')).toString) ++ "Tilde"
  else if key.contains '{' then
    match phrase with
    | some ws@(_ :: _) => ws.getLast!
    | _ => clean key
  -- `\gamma^T` next to `\gamma_T`
  else if key.endsWith "^" then clean key ++ "Upper"
  -- `R_b^-`, `z_+`
  else if key.endsWith "^-" || key.endsWith "_-" then clean key ++ "Minus"
  else if key.endsWith "^+" || key.endsWith "_+" then clean key ++ "Plus"
  -- `T'` next to `T`
  else if key.endsWith "'" && d.globs.any (fun o => o.key == Math.markBase g.key) then clean key ++ "Prime"
  -- the family `M_r` next to the constant `M`
  else if g.family && d.globs.any (fun o => o.key == g.key && !o.family) then clean key ++ "Family"
  else clean key

/-- Names that `#leanify_article`, `#leanify_semantics` and `#leanify_certify`
declare in an article's namespace. -/
def reservedNames : List String :=
  ["G", "assembled", "b", "blocks", "bodyLine", "certificate", "claim", "claimCount", "claimRanks",
   "compiled", "definitionCount", "doc", "env", "envs", "envsEq", "finished", "lex", "lexSegmented",
   "macros", "mode", "model", "next", "paragraphs", "preamble", "ranAll", "ranChain", "rankedOk",
   "segFinished", "sentences", "sentencesRaw", "sentsSplit", "source", "sourceHash", "start", "t",
   "verifiedClaims", "vocab"]

/-- Prefixes of the numbered names they declare (`claim3`, `wellDefined0`, …). -/
def generatedPrefixes : List String :=
  ["claim", "meaningful", "obligation", "wellDefined", "welldef", "holds", "verified", "refuted", "lex",
   "defined", "proof", "refute"]

def isReservedName (n : String) : Bool :=
  reservedNames.contains n || generatedPrefixes.any fun p =>
    n.startsWith p && n.length > p.length && (n.drop p.length).all Char.isDigit

/-- The Lean name of definition `i`: its symbol, or its phrase, made unique by the
definition's index when an earlier definition has the same name. -/
def defName (d : Doc) (i : Nat) : String :=
  let n := defNameRaw d i
  let n := if (List.range i).any (fun j => defNameRaw d j == n) then s!"{n}{i}" else n
  -- a symbol whose name the commands use for themselves (`G`) gets a suffix
  if isReservedName n then n ++ "Def" else n

/-- A type of the text by its key: its letter, or the formula that has made it: `A` for the elements of a subset `A` (`\@SA`), `X\times Y` for the
product (`\@PX\times Y`), `G/N` for the quotient (`\@QGN`). -/
def typeKeyTex (key : Codes) : String :=
  match key with
  | 92 :: 64 :: kind :: r =>
    let s := match kind, r.reverse with
      -- (a quotient: by a letter, or by a relation, whose key ends with `~`)
      | 81, 126 :: n :: g => Codes.toString g.reverse ++ "/" ++ by_ n
      | 81, n :: g => Codes.toString g.reverse ++ "/" ++ by_ n
      | 79, _ => Codes.toString r ++ "^{\\mathrm{op}}"
      | 85, _ => "\\bigsqcup " ++ Codes.toString r
      | _, _ => Codes.toString r
    ["\\@S", "\\@P", "\\@T", "\\@V", "\\@W", "\\@B", "\\@I"].foldl (fun s m => s.replace m "") s
  | _ => Codes.toString key
where
  by_ (n : Nat) : String := match Notation.symOfCode n with
    | some c => "{\\" ++ Codes.toString c ++ "}"
    | none => String.singleton (Char.ofNat n)

/-- The earlier definitions that definition `i` goes on with: on the whole domain of the last of them, its value is that of this one
(`Let $a_n=0$ for $n\ge2$ and $a_1=5$.`: one family on the union of the ranges). -/
def Doc.goesOn (d : Doc) (i : Nat) : List Nat :=
  go i i
where
  go : Nat → Nat → List Nat
    | 0, _ => []
    | k + 1, i => match d.values[i]? with
      | some (.lam _ _ (.cases (.app p (.loc 0)) (.app (.glob j) (.loc 0)) _)) =>
        if (d.globs[j]?).any (·.doms.head? == some (some p)) then j :: go k j else []
      | _ => []

/-- The definitions of the article as the readings print them. -/
def Doc.printNames (d : Doc) : PrintNames :=
  let names := d.placedNames.toArray
  let types := (d.globs.map (·.ty)).toArray
  let values := d.values.toArray
  -- (signs that stand in every reading are no names of definitions)
  let again := (List.range names.size).filter fun i => ["\\mathbb{R}", "\\infty", "\\top"].contains names[i]! || (List.range i).any fun j =>
    names[j]? == names[i]? && (values[j]? != values[i]? || types[j]? != types[i]?) && !(d.goesOn i).contains j
  { name := fun i => names.getD i s!"g_\{{i}}", type := fun i => types.getD i .prop, lean := defName d, again
    keys := names.toList.map nameKey, parts := names.toList.map nameParts, letters := d.tyVars.map fun e => typeKeyTex e.1 }

end Leanify
