import Leanify.Math

/-! # Sentences and their environments

The article body is split into sentences. Each sentence records its enclosing
environment (a result, a proof, or ordinary text), the label of that
environment, the result a proof belongs to, and its source span. Displayed
equations belong to the sentence that contains them; a display ending in a
period ends its sentence. Figures, tables and the bibliography are not
sentences of the mathematical text. -/
namespace Leanify

/-- Whether the group of a formula that opens in front of `rest` only colours what stands in it, as the macro of a revision does (`\newcommand{\rev}[1]{{\color{red}#1}}`): a comma or another
sign at the end of a formula or in front of a wide space, `{,}\qquad`, or a wide space with the words of the formula behind it, `{\qquad b\in B}`. `before`: the token in front of it. Not the
comma of `3{,}14`, and no exponent. -/
def looseGroup (before : Option Tok) (rest : List PTok) : Bool :=
  let wide (t : Tok) : Bool := t == .cmd w!"quad" || t == .cmd w!"qquad"
  match rest with
  | a :: b :: r =>
    -- (`\text{,}`: the argument of a command)
    let argument : Bool := match before with
      | some (.cmd c) => [w!"text", w!"textrm", w!"textup", w!"textit", w!"textbf", w!"textnormal", w!"mbox", w!"hbox", w!"mathrm", w!"mathbf", w!"mathit", w!"mathsf", w!"mathtt",
          w!"operatorname", w!"sqrt", w!"frac", w!"tfrac", w!"dfrac", w!"hat", w!"bar", w!"tilde", w!"overline", w!"underline", w!"mathop", w!"mathbin", w!"mathrel", w!"mathpunct",
          w!"mathord", w!"mathopen", w!"mathclose", w!"phantom"].contains c
      | some (.msym c) => c == 94 || c == 95
      | _ => false
    if argument then false else
    if [Tok.msym 44, .msym 46, .msym 59].contains a.tok && b.tok == .rbrace then
      match r with
      | [] => true
      | c :: _ => wide c.tok || (match c.tok with | .finish _ | .mclose | .csym 92 | .msym 38 | .ref .label _ => true | _ => false)
    else wide a.tok && (match before with
      | some .mopen | some (.mvar _) | some (.mnum _) | some (.msym _) | some (.csym _) | some (.begin _) => true
      | _ => false)
  | _ => false

/-- The tokens without the braces of such groups. `st`: the open groups, `true` for one whose braces are left out. -/
def dropLoose : Option Tok → List Bool → List PTok → List PTok
  | _, _, [] => []
  | before, st, t :: ts => match t.tok with
    | .lbrace => if t.math && looseGroup before ts then dropLoose before (true :: st) ts else t :: dropLoose (some .lbrace) (false :: st) ts
    | .rbrace => match st with
      | true :: st => dropLoose before st ts
      | _ :: st => t :: dropLoose (some .rbrace) st ts
      | [] => t :: dropLoose (some .rbrace) [] ts
    | tok => t :: dropLoose (some tok) st ts

/-- `lexBlock` without the braces of groups that only colour what stands in them (`dropLoose`). -/
def lexText (macros : Macros) (block : Codes) (st : List Bool) : Option (List PTok × List Bool) :=
  (lexBlock macros block st).map fun (ts, st) => (dropLoose none [] ts, st)

inductive EnvKind where
  | text | result (name : Codes) | proof
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

structure Context where
  kind : EnvKind := .text
  /-- Sequential index of the environment (0 for ordinary text). -/
  env : Nat := 0
  label : Codes := []
  /-- For a proof: the label of the result it proves. -/
  proves : Codes := []
  sec : Nat := 0
  /-- The items of lists that the sentence is in, the innermost first (each `\item`
  of the article has a number of its own): the heading of a case, `\item
  \emph{$x\ge0$.}`, is a hypothesis of the sentences of its item. -/
  items : List Nat := []
  /-- A result whose heading cites its source (`\begin{lemma}[{\cite[Theorem 2]{b}}]`): a
  result quoted from the literature. If the article gives no proof of it, it is an
  assumption of the article, and the reports name it as one. -/
  quoted : Bool := false
  /-- A sentence of the running text that binds letters for the results after it, stated in
  this result (`Standing.expand`): its place in the source is in the text. -/
  standing : Bool := false
  /-- A sentence of a paragraph of plain text in the notions block
  (`\begin{leanifynotions}`): the paragraph is read as a definition, and a sentence of it
  that defines nothing is commentary, as in the running text. -/
  notions : Bool := false
  /-- The labels of the items that the sentence is in (`\item\label{i} If $x>1$, …`): they name its claims. -/
  itemLabels : List Codes := []
  /-- The labels in a list that is the statement of the sentence (`Then: \begin{enumerate} \item\label{i} …`), item by item: `[]` for an item without one. -/
  partLabels : List Codes := []
  /-- What a sentence of the standing context is in the text: `1`: `Let …`; `3`: an assumption; `2`: an assumption of which the words do not say whether it
  holds in the results; `4`: `In this example, let …`, of which they do not say it either; `0` for every other sentence. -/
  ofText : Nat := 0
  /-- The letters that such a sentence introduces anew: what the text has said of them before does not hold any more. -/
  anew : List Codes := []
  /-- The letters of which the running text assumes something that this result does not state (`Standing.expand`): it cannot take them from the text. -/
  assumed : List Codes := []
  /-- A proof whose title, or the title of its section, names the result by its label (`Proof of Theorem~\ref{l}`). -/
  titled : Bool := false
  /-- A result whose label is that of a result before it, too: a proof behind it finds it by its number (`Context.key`). -/
  again : Bool := false
  /-- The headings that say for what the sentence holds, or state something, and that no claim has, by their places in the source: that of its result or
  proof (`\begin{theorem}[for $a\ge5$]`, `Segment.conditional`), and that of its item or paragraph (`\item \emph{Only for large numbers.}`). The reports list
  them. -/
  headings : List (Nat × Nat) := []
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The name by which a proof finds the result that it proves: the label of the result; of
a result without a label, a name of its environment, which no label of an article is. -/
def resultKey (label : Codes) (env : Nat) : Codes :=
  if label.isEmpty then w!"@result" ++ (Nat.toDigits 10 env).map Char.toNat else label

/-- The name by which a proof finds this result (`resultKey`). -/
def Context.key (c : Context) : Codes := resultKey (if c.again then [] else c.label) c.env

/-- The label of the result that a proof proves, for a report: none for a result without
a label. -/
def provesLabel (proves : Codes) : Codes := if proves.take 7 == w!"@result" then [] else proves

structure Sentence where
  ctx : Context
  toks : List PTok
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

namespace Segment

def wResults : List Codes := [w!"theorem", w!"lemma", w!"corollary", w!"proposition", w!"definition",
  w!"remark", w!"example", w!"conjecture"]
/-- The environment of an assumption (`\begin{assumption}\label{a}`): its sentences are of the
running text, with its label, by which a result states them (`Standing.assumed`). -/
def wAssumption : Codes := w!"assumption"
/-- The environment that the lexer puts around a paragraph of the notions block
(`Lex.wrapNotions`). -/
def wNotion : Codes := w!"leanifynotion"
def wSkipEnvs : List Codes := [w!"figure", w!"figure*", w!"table", w!"table*", w!"thebibliography",
  w!"tikzpicture", w!"center"]

def isUpper (c : Nat) : Bool := 65 ≤ c && c ≤ 90

/-- Does a text period end the sentence, given the following token? -/
def endsAfter : List PTok → Bool
  | [] => true
  | t :: _ =>
    match t.tok with
    | .word (c :: _) => isUpper c
    | .par | .begin _ | .finish _ | .cmd _ | .mopen => true
    | _ => false

/-- Abbreviations whose period does not end a sentence (`cf.`, `resp.`, `Thm.`). -/
def wAbbrevs : List Codes :=
  [w!"cf", w!"resp", w!"vs", w!"viz", w!"approx", w!"al", w!"Thm", w!"Lem", w!"Prop", w!"Cor",
   w!"Def", w!"Rem", w!"Ex", w!"Eq", w!"Eqs", w!"Fig", w!"Sec", w!"Ch", w!"Ref", w!"Refs", w!"No"]

/-- Is the period after these tokens (latest first) that of an abbreviation? The
second period of `i.e.` and `e.g.` is one too. -/
def abbrevBefore : List PTok → Bool
  | ⟨.word w, _, false⟩ :: rest =>
    wAbbrevs.contains w ||
      (match w, rest with
        | [101], ⟨.punct 46, _, false⟩ :: ⟨.word [105], _, false⟩ :: _ => true
        | [103], ⟨.punct 46, _, false⟩ :: ⟨.word [101], _, false⟩ :: _ => true
        -- (`s.t.` and `w.r.t.`, which need their object)
        | [116], ⟨.punct 46, _, false⟩ :: ⟨.word [115], _, false⟩ :: _ => true
        | [116], ⟨.punct 46, _, false⟩ :: ⟨.word [114], _, false⟩ :: _ => true
        | _, _ => false)
  | _ => false

/-- Is the period after these tokens (latest first) that of an abbreviation of single letters (`a.e.`, `a.s.`, `w.l.o.g.`, `i.i.d.`), or of `wlog.`, and
is a formula or a display next? The period may end a sentence too (`Let $X$ and $Y$ be i.i.d. Then …`), but the formula after it belongs to the abbreviation
(`for a.e. $x$`, `Suppose w.l.o.g. $x>0$`): cut there, a condition would become a claim. -/
def abbrevAndFormula (cur ts : List PTok) : Bool :=
  (match ts with
    | ⟨.mopen, _, _⟩ :: _ => true
    | ⟨.begin e, _, _⟩ :: _ => Lex.wDisplayEnvs.contains e
    | _ => false) &&
  (match cur with
    | ⟨.word w, _, false⟩ :: rest =>
      [w!"wlog", w!"Wlog", w!"WLOG", w!"wrt", w!"st"].contains w ||
        (w.length == 1 && (match rest with
          | ⟨.punct 46, _, false⟩ :: ⟨.word v, _, false⟩ :: _ => v.length == 1
          | _ => false))
    | _ => false)

/-- The words (the latest first) `the following [three] [statements] are [all] equivalent`. -/
def equivWords (ts : List PTok) : Bool :=
  let ws : List Codes := (ts.take 7).map fun p => match p.tok with | .word w => w.map Lex.lower | _ => []
  let opt (l : List Codes) (ws : List Codes) : List Codes := match ws with
    | w :: r => if l.contains w then r else ws
    | [] => []
  match ws with
  | e :: r =>
    e == w!"equivalent" &&
    (match opt [w!"all", w!"pairwise", w!"mutually"] r with
      | a :: r => a == w!"are" &&
        (opt [w!"two", w!"three", w!"four", w!"five", w!"six", w!"seven", w!"eight"]
          (opt [w!"statements", w!"conditions", w!"assertions", w!"properties", w!"claims"] r)).head? == some w!"following"
      | [] => false)
  | [] => false

/-- Does the current sentence (latest token first) end with `the following are
equivalent:`, or `the following are equivalent for a real number $x$:`? Its list then belongs
to it. -/
def tfaeIntroEq : List PTok → Bool
  | ⟨.punct 58, _, false⟩ :: rest =>
    equivWords rest ||
    -- (the range after `for`: no other sentence sign between)
    (let range := rest.takeWhile fun p => !(match p.tok with | .word w => w == w!"for" | .punct 58 | .punct 59 | .par => true | _ => false)
     range.length < rest.length && equivWords (rest.drop (range.length + 1)))
  | _ => false

/-- Does the current sentence end with `the following are equivalent:` or `exactly one of
the following statements holds:`? Its list then belongs to it. -/
def tfaeIntro : List PTok → Bool
  -- (`exactly one of the following two statements holds:`)
  | ⟨.punct 58, _, false⟩ :: ⟨.word h, _, _⟩ :: rest =>
    let ws := (rest.take 8).filterMap fun t => match t.tok with | .word w => some w | _ => none
    (([w!"holds", w!"occurs", w!"true"].contains h) && ws.contains w!"following" && ws.contains w!"one" &&
      (ws.contains w!"exactly" || ws.contains w!"Exactly")) || tfaeIntroEq (⟨.punct 58, 0, false⟩ :: ⟨.word h, 0, false⟩ :: rest)
  | cur => tfaeIntroEq cur

/-- Does the current sentence (latest token first) run on into a list? It does when it
stops at a word that needs its object (`Every copula $C$ satisfies`, `Then`, `we have`,
`such that`), or announces the list (`the following hold:`). The items of the list then
belong to the sentence: they are its statements, one after the other. -/
def listIntro : List PTok → Bool
  | ⟨.word w, _, false⟩ :: _ =>
    [w!"satisfies", w!"obeys", w!"have", w!"has", w!"that", w!"then", w!"Then"].contains w
  | ⟨.punct 58, _, false⟩ :: rest =>
    let ws := (rest.take 4).filterMap fun p => match p.tok with | .word w => some w | _ => none
    ((ws.head?.any fun w => [w!"hold", w!"holds", w!"true"].contains w) &&
      (ws.contains w!"following" || ws.contains w!"Following")) ||
    -- (`We have the following:`)
    ws.take 3 == [w!"following", w!"the", w!"have"] ||
    -- (`The following three statements are all true:`)
    (let back := (rest.take 8).map fun p => match p.tok with | .word w => if p.math then [] else w | _ => []
     let what := back.dropWhile [w!"hold", w!"holds", w!"true", w!"are", w!"is", w!"all", w!"both"].contains
     let opt (ls ws : List Codes) : List Codes := match ws with | w :: r => if ls.contains w then r else ws | [] => []
     (back.head?.any [w!"hold", w!"holds", w!"true"].contains) &&
       (opt [w!"two", w!"three", w!"four", w!"five", w!"six", w!"seven", w!"eight", w!"nine", w!"ten"]
         (opt [w!"statements", w!"statement", w!"assertions", w!"assertion", w!"claims", w!"claim", w!"properties", w!"property", w!"facts", w!"relations",
           w!"inequalities", w!"identities", w!"equalities", w!"equations", w!"estimates", w!"bounds"] what)).head?.any [w!"following", w!"Following"].contains)
  | _ => false

/-- What stands behind `\item` in a proof, without the label `[If]`: it says which direction of an equivalence is proved there. -/
def dropIfLabel : List PTok → List PTok
  | ts@(⟨.punct 91, _, false⟩ :: ⟨.word w, _, false⟩ :: ⟨.punct 93, _, false⟩ :: r) => if w.map Lex.lower == w!"if" then r else ts
  | ts => ts

/-- `The following statements hold.` (latest token first), and a list right after it: the
period announces the list as a colon would (`The following statements hold:`). -/
def listIntroPeriod (cur : List PTok) (ts : List PTok) : Bool :=
  (match ts with
    | ⟨.begin e, _, false⟩ :: _ => Lex.wListEnvs.contains e
    | _ => false) &&
  (listIntro (⟨.punct 58, 0, false⟩ :: cur) || tfaeIntroEq (⟨.punct 58, 0, false⟩ :: cur))

/-- The current sentence (latest token first) without its colon after a word that needs its object
(`Then:`, `we have:`, `such that:`), before a list: the list is that object, as without the colon. -/
def dropColon (cur : List PTok) : List PTok :=
  match cur with
  | ⟨.punct 58, _, false⟩ :: rest => if listIntro rest && (match rest with | ⟨.word _, _, _⟩ :: _ => true | _ => false) then rest else cur
  | _ => cur

/-- `… with the following property.`, `… such that the following holds.` (reversed): the next
sentence states the property, and belongs to this one. -/
def followingIntro : List PTok → Bool
  | ⟨.word p, _, false⟩ :: ⟨.word f, _, false⟩ :: ⟨.word t, _, false⟩ :: _ =>
    t == w!"the" && f == w!"following" && (p == w!"property" || p == w!"holds")
  | _ => false

/-- Index of the token closing the current display environment `e`. -/
def displayEnd (e : Codes) : List PTok → Nat → Option Nat
  | [], _ => none
  | t :: ts, i => if t.tok == .finish e then some i else displayEnd e ts (i + 1)

/-- Skip an optional bracketed environment title at text level. -/
def skipTitle : List PTok → List PTok × List PTok
  | t :: ts =>
    if t.tok == .punct 91 then
      let rec go : Nat → List PTok → List PTok → Nat → List PTok × List PTok
        | 0, acc, r, _ => (acc.reverse, r)
        | _ + 1, acc, [], _ => (acc.reverse, [])
        | g + 1, acc, u :: us, depth =>
          if !u.math && u.tok == .punct 93 && depth == 0 then (acc.reverse, us)
          else if !u.math && u.tok == .punct 91 then go g (u :: acc) us (depth + 1)
          else if !u.math && u.tok == .punct 93 then go g (u :: acc) us (depth - 1)
          else go g (u :: acc) us depth
      go (ts.length + 1) [] ts 0
    else ([], t :: ts)
  | [] => ([], [])

/-- Whether a heading says for what its result holds: with a formula that states something (`[Case $a\ge5$]`), with a word such as `if` or `only`, or with
`for` at its beginning (`[for positive numbers]`). A name, a year, a citation or `[Bounds for $x$]` does not. -/
def conditional (title : List PTok) : Bool :=
  let signs : List Codes := [w!"le", w!"leq", w!"leqslant", w!"ge", w!"geq", w!"geqslant", w!"ne", w!"neq", w!"ll", w!"gg", w!"in", w!"notin", w!"subset",
    w!"subseteq", w!"subsetneq", w!"supset", w!"supseteq", w!"mid", w!"nmid", w!"equiv"]
  let ws := title.filterMap fun p => match p.tok with | .word w => if p.math then none else some (w.map Lex.lower) | _ => none
  title.any (fun p => p.math && match p.tok with | .msym c => [60, 61, 62].contains c | .cmd n => signs.contains n | _ => false) ||
  ws.any [w!"if", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming", w!"assume", w!"suppose", w!"supposing", w!"only", w!"except",
    w!"conditional", w!"conditionally"].contains ||
  (match ws with
    | w :: r => [w!"for", w!"under", w!"given"].contains w ||
        ([w!"in", w!"with"].contains w && (title.any (·.math) || r.any [w!"case", w!"cases"].contains))
    | [] => false)

/-- The place of the heading `title` at the start of `ts`, if it says for what its result holds. -/
def headingPlace (title ts : List PTok) : Option (Nat × Nat) :=
  if !conditional title then none else
  match title, ts[title.length + 1]? with
  | a :: _, some b => some (a.pos, b.pos)
  | _, _ => none

structure St where
  out : List Sentence := []
  cur : List PTok := []
  ctx : Context := {}
  envCount : Nat := 0
  lastResult : Codes := []
  /-- The labels of the results so far. -/
  resultLabels : List Codes := []
  sec : Nat := 0
  skipDepth : Nat := 0
  /-- Inside the list of a sentence `… the following are equivalent:`: its items
  belong to the sentence. -/
  tfae : Bool := false
  /-- The open list items, the innermost first (`0`: a list before its first item),
  and the number of items so far. -/
  items : List Nat := []
  itemCount : Nat := 0
  /-- The result that the section is the proof of (`\subsection{Proof of Theorem~\ref{l}}`), up to the next sectioning command. -/
  secTarget : Codes := []
  /-- The last result has its proof, or stands before the section. -/
  proved : Bool := false
  /-- The labels in the open items so far, with the number of the item. -/
  labels : List (Nat × Codes) := []
  /-- The list of the sentence is its statement (`Then: \begin{enumerate} …`): the labels of its items. -/
  parts : Option (List Codes) := none
  /-- The headings of the item or the paragraph that the next sentence has to list (`Context.headings`). -/
  heads : List (Nat × Nat) := []
  /-- The words of the last heading, if no sentence stands behind it so far (`St.settle`). -/
  title : List PTok := []
  deriving Inhabited, Lean.ToExpr

/-- The label of a proof that is a section (`\subsection{Proof of Theorem~\ref{l}}`):
it ends at the next sectioning command. -/
def secProofLabel : Codes := w!"@section"

/-- The label of a proof that the article writes without an environment (`\textbf{Proof.} … \qed`, `Lex.proofHeading`): it ends at its mark, and where a proof
that is a section does. -/
def handProofLabel : Codes := w!"@proof"

def St.handProof (s : St) : Bool := s.ctx.kind == .proof && s.ctx.label == handProofLabel

def St.secProof (s : St) : Bool := s.ctx.kind == .proof && (s.ctx.label == secProofLabel || s.ctx.label == handProofLabel)

/-- The result that a proof without a title proves: the last one before it. In a section `Proof of Theorem~\ref{l}` it is that theorem,
except after a lemma of the section that has no proof yet. -/
def St.nextProved (s : St) : Codes := if s.secTarget.isEmpty || !s.proved then s.lastResult else s.secTarget

/-- The environments that are proved. -/
def wProved : List Codes := [w!"theorem", w!"lemma", w!"corollary", w!"proposition"]

/-- The words of a heading that begin a case (`Case 2.`, `Base case.`, `Induction step.`):
such a heading is read as a case. -/
def wCaseWords : List Codes := [w!"case", w!"cases", w!"base", w!"induction", w!"inductive"]

/-- The words of a heading that say what the text after it is, if it is no claim (`\emph{Assumption.} $x>0$.`): such a heading is not passed over. -/
def wRoleWords : List Codes := [w!"assumption", w!"assumptions", w!"hypothesis", w!"hypotheses", w!"condition", w!"conditions", w!"conjecture", w!"question", w!"problem",
  w!"counterexample", w!"counterexamples", w!"wrong", w!"false", w!"incorrect"]

/-- Verbs that make a statement of the words of a heading. -/
def wHeadingVerbs : List Codes := [w!"is", w!"are", w!"was", w!"were", w!"be", w!"does", w!"do", w!"has", w!"have", w!"had", w!"holds", w!"hold", w!"satisfies", w!"satisfy",
  w!"contains", w!"contain", w!"lies", w!"lie", w!"belongs", w!"belong", w!"divides", w!"divide", w!"equals", w!"exceeds", w!"exceed", w!"exists", w!"exist", w!"converges",
  w!"converge", w!"diverges", w!"diverge", w!"tends", w!"tend", w!"vanishes", w!"vanish", w!"admits", w!"admit", w!"attains", w!"attain", w!"commutes", w!"commute",
  w!"generates", w!"generate", w!"intersects", w!"intersect", w!"implies", w!"imply", w!"follows", w!"follow", w!"fails", w!"fail", w!"depends", w!"depend", w!"determines",
  w!"determine", w!"preserves", w!"preserve", w!"embeds", w!"embed", w!"extends", w!"extend", w!"acts", w!"act", w!"splits", w!"grows", w!"grow", w!"gives", w!"give",
  w!"yields", w!"yield", w!"means", w!"denotes", w!"denote", w!"coincides", w!"coincide", w!"agrees", w!"agree", w!"becomes", w!"become", w!"remains", w!"remain",
  w!"increases", w!"decreases", w!"maps", w!"takes", w!"take", w!"can", w!"cannot", w!"may", w!"must", w!"will", w!"shall", w!"we", w!"let", w!"suppose", w!"assume"]

/-- Whether the words of a heading state something, `\emph{Every} integer is a real number.`: with a verb, or as a statement begins. `Growth of the sequence.`
is a title. -/
def statement (title : List PTok) : Bool :=
  let ws := title.filterMap fun p => match p.tok with | .word w => if p.math then none else some (w.map Lex.lower) | _ => none
  ws.dropLast.any wHeadingVerbs.contains || (ws.getLast?.any fun w => wHeadingVerbs.contains w && ![w!"maps", w!"means", w!"acts"].contains w) || (ws.head?.any fun w => [w!"every", w!"each", w!"any", w!"no", w!"some", w!"there", w!"it", w!"this", w!"these", w!"not", w!"either",
    w!"neither", w!"both"].contains w)

/-- Whether the words of a heading assume something, `\emph{Suppose that the number is negative.}`: what follows has the assumption, also in a proof. -/
def assumes (title : List PTok) : Bool :=
  title.any fun p => match p.tok with | .word w => !p.math && [w!"assume", w!"suppose", w!"let"].contains (w.map Lex.lower) | _ => false

/-- Whether the emphasis ends before the period, `\emph{Every} integer …`: the closing brace leaves a gap behind a word or a formula. -/
def endsEarly : List PTok → Bool
  | a :: b :: r =>
    let width : Option Nat := match a.tok with | .word w => if a.math then none else some w.length | .mclose => some 1 | _ => none
    let gap : Nat := match b.tok with | .punct _ => 1 | _ => 2
    (width.any fun n => a.pos + n + gap ≤ b.pos) || endsEarly (b :: r)
  | _ => false

/-- A heading of words alone (`\item[\emph{Monotonicity.}]`, `\item\label{i}\emph{Step 1.}`,
`\emph{Notation.}` at the start of a paragraph), and not that of a case: it is not a
sentence of the text. In a proof it organizes the proof, as the heading of a paragraph does;
elsewhere it is passed over. -/
def wordHeading : List PTok → Bool
  | ⟨.cmd h, _, _⟩ :: rest =>
    (h == w!"@heading" || h == w!"@paraheading") && !rest.isEmpty &&
        rest.all (fun p => match p.tok with | .word _ | .punct _ | .ref .label _ => true | _ => false) &&
        !(match rest.findSome? (fun p => match p.tok with | .word w => some w | _ => none) with
          | some w => wCaseWords.contains (w.map Lex.lower) || wRoleWords.contains (w.map Lex.lower)
          | none => true)
  | _ => false

/-- What the emphasised words at the beginning of an item are (`\item \emph{…`, `@heading`). -/
inductive HeadingUse where
  /-- A heading. -/
  | heading
  /-- The beginning of a sentence. -/
  | words
  /-- A title in the list of a sentence (`Then the following hold: \begin{enumerate} \item \emph{Growth.} $n^2\ge n$.`), which is no part of it: what follows. -/
  | title (rest : List PTok)
  /-- A formula before an empty line, `\item \emph{$x\ge0$.}`: the condition of what follows, or a claim. It is not read. -/
  | unclear

/-- The place of the heading of words alone that the mark `t` begins and that ends with the first full stop of `ts`, if it says for what its item holds or states something: no claim has it
(`Context.headings`). -/
def headingSaid (t : PTok) (ts : List PTok) : List (Nat × Nat) :=
  let title := ts.takeWhile fun p => p.tok != .punct 46
  let words := title.filter fun p => match p.tok with | .ref .label _ => false | _ => true
  match words, ts.drop title.length with
  | a :: _, dot :: _ => if wordHeading (t :: title ++ [dot]) && (conditional words || statement words) then [(a.pos, dot.pos)] else []
  | _, _ => []

/-- The use of the mark `t` of a heading before the tokens `ts`. `\item \emph{Every} integer is a real number.` is a sentence, and so is an item that is emphasised as a
whole, `\item \emph{$x^2\ge0$.}`, but for the cases of a proof. `inSentence`: the item belongs to the sentence before the list. -/
def headingUse (isProof inSentence : Bool) (t : PTok) (ts : List PTok) : HeadingUse :=
  let ends (p : PTok) : Bool := match p.tok with | .begin _ | .finish _ | .par => !p.math | .cmd c => !p.math && c == w!"item" | _ => false
  let title := ts.takeWhile fun p => p.tok != .punct 46 && !ends p
  let isCase : Bool := title.findSome? (fun p => match p.tok with | .word w => some (w.map Lex.lower) | _ => none) |>.any fun w => wCaseWords.contains w || wRoleWords.contains w
  if isCase then .heading else
  match ts.drop title.length with
  | dot :: rest =>
    if dot.tok != .punct 46 then .words else
    let inWords : Bool := wordHeading (t :: title ++ [dot])
    let label (p : PTok) : Bool := match p.tok with | .ref .label _ => true | _ => false
    -- (`none`: at the end of the paragraph)
    let alone : Option Bool := (rest.dropWhile fun p => label p || p.tok == .par).head?.map ends
    if inWords then
      -- (`\item \emph{Strong duality.}`, and nothing behind it, is no heading)
      if inSentence && alone == some true then .words
      else if !statement title then (if inSentence && !conditional title then .title (title.filter label ++ rest) else .heading)
      else if isProof && alone != some true && !endsEarly title then .heading else .words
    else if endsEarly title || (alone == some true && !isProof) then .words
    else if alone == none && !isProof then .unclear else .heading
  | [] => .words

/-- The sentence `toks`, from `start` to `stop` in the source, with what is known where it stands. -/
def St.keep (s : St) (toks : List PTok) (start stop : Nat) : St :=
  let c : Context := { s.ctx with items := s.items.filter (· != 0), itemLabels := (s.labels.filter fun l => s.items.contains l.1).map (·.2),
                                  partLabels := s.parts.getD [], headings := s.ctx.headings ++ s.heads }
  { s with out := ⟨c, toks, start, stop⟩ :: s.out, cur := [], parts := none, heads := [], title := [] }

/-- At the end of an item, a result or a proof: a heading behind which nothing stands is a sentence, `\item \emph{Strong duality.}`. In a proof it is one if it
states something. -/
def St.settle (s : St) : St :=
  match s.title, s.ctx.kind with
  | [], _ | _, .text => { s with title := [] }
  | t :: r, .result _ => { s with heads := s.heads.filter (·.1 < t.pos) }.keep (t :: r) t.pos (((t :: r).getLast?.getD t).pos + 1)
  | t :: r, .proof => match s.out with
    | x :: out => if statement (t :: r) then { s with out := { x with toks := t :: r } :: out, heads := [], title := [] } else { s with title := [] }
    | [] => s

def flush (s : St) : St :=
  match s.cur with
  | [] => s
  | c =>
    let toks := c.reverse
    -- (formulas that begin a paragraph as a heading does, `\emph{$x\ge0$.}`: only a proof has cases. `\paragraph{Uniqueness.}` is such a heading)
    let toks := match toks with
      | ⟨.cmd h, p, m⟩ :: r =>
        if h == w!"@paraheading" && s.ctx.kind != .proof && r.any (·.math) then r
        else if (h == w!"paragraph" || h == w!"subparagraph") && (s.ctx.kind == .proof || (s.ctx.kind != .text && !r.any (·.math))) then ⟨.cmd w!"@paraheading", p, m⟩ :: r else toks
      | _ => toks
    let start := (toks.headD default).pos
    let stop := (c.headD default).pos + 1
    let keep (toks : List PTok) : St := s.keep toks start stop
    match wordHeading toks, toks with
    | true, t :: r =>
      let r := r.filter fun p => match p.tok with | .ref .label _ => false | _ => true
      -- (what the heading says beside a title)
      let said : List (Nat × Nat) := match r.head?, r.getLast? with
        | some a, some b => if conditional r || statement r then [(a.pos, b.pos)] else []
        | _, _ => []
      if s.ctx.kind == .proof && !assumes r then { keep ({ t with tok := .cmd w!"@paraheading" } :: r) with heads := said, title := r }
      -- (`\emph{Every square is nonnegative.}` at the beginning of a paragraph)
      else if statement r then keep r
      else { s with cur := [], heads := s.heads ++ said, title := r }
    | _, _ => keep toks

def isLabel (t : PTok) : Bool := match t.tok with | .ref .label _ => true | _ => false

/-- The marks at the end of a proof or a result, `$\Box$`, where they stand alone in a formula (`Lex.wEndMarks` for `\qed`). -/
def wEndSymbols : List Codes := [w!"Box", w!"square", w!"blacksquare", w!"qed", w!"qedsymbol", w!"diamond", w!"Diamond", w!"triangle", w!"blacktriangle", w!"lozenge",
  w!"blacklozenge"]

def isEndMark (t : PTok) : Bool := match t.tok with | .cmd n => Lex.wEndMarks.contains n | _ => false

/-- Whether the formula that opens before `ts` is a mark alone at the end of a paragraph, `$\Box$`: the text behind it. `cur`: the tokens of the sentence so far.
Behind a word it is a symbol of the article (`the operator $\Box$`). -/
def endSymbol (cur ts : List PTok) : Option (List PTok) :=
  match ts with
  | ⟨.cmd n, _, _⟩ :: ⟨.mclose, _, _⟩ :: r =>
    if !wEndSymbols.contains n || !(cur.head?.all fun p => p.tok == .mclose || p.math) then none else
    let r := match r with | ⟨.punct 46, _, _⟩ :: r => r | _ => r
    if r.head?.all (fun p => match p.tok with | .par | .begin _ | .finish _ => true | _ => false) then some r else none
  | _ => none

/-- The words of a sentence in lower case, without numbers, if it has no formula: `This completes the proof of Theorem~\ref{l}.` -/
def wordsAlone (ts : List PTok) : Option (List Codes) :=
  if ts.any (·.math) then none else some (ts.filterMap fun p => match p.tok with | .word w => if w.all Lex.isDigit then none else some (w.map Lex.lower) | _ => none)

/-- The things that a proof proves. -/
def wProvenThings : List Codes := [w!"theorem", w!"lemma", w!"proposition", w!"corollary", w!"claim", w!"assertion", w!"statement", w!"result"]

/-- `This completes the proof.`, `The proof of the theorem is complete.`: the proof is over. -/
def endsProof (ts : List PTok) : Bool :=
  match wordsAlone ts with
  | none => false
  | some ws =>
    let ws := ws.dropWhile [w!"and", w!"now", w!"finally", w!"hence", w!"thus", w!"therefore", w!"so"].contains
    -- (`the proof`, `the proof of the theorem`; the words behind it)
    let proof (ws : List Codes) : Option (List Codes) := match ws with
      | a :: b :: r => if (a == w!"the" || a == w!"our") && b == w!"proof" then
          match r with
          | o :: r1 => if o != w!"of" then some r else
            match r1.dropWhile [w!"the", w!"main", w!"this"].contains with
            | k :: r2 => if wProvenThings.contains k && k != w!"claim" then some r2 else none
            | [] => none
          | [] => some []
        else none
      | _ => none
    match ws with
    | a :: v :: r =>
      if (a == w!"this" || a == w!"that" || a == w!"which") && [w!"completes", w!"finishes", w!"concludes", w!"ends"].contains v then proof r == some []
      else match proof ws with
        | some [i, c] => i == w!"is" && [w!"complete", w!"completed", w!"finished", w!"done", w!"over"].contains c
        | some [i, n, c] => i == w!"is" && (n == w!"now" || n == w!"thus" || n == w!"therefore") && [w!"complete", w!"completed", w!"finished"].contains c
        | _ => false
    | _ => false

/-- A last sentence of a proof that only says that the theorem is proved: `This completes the proof.`, `This proves the claim.`, `The theorem follows.`, `We are
done.` The result has to follow from the steps before it. -/
def saysProved (ts : List PTok) : Bool :=
  endsProof ts || match wordsAlone ts with
    | none => false
    | some ws =>
      let ws := ws.dropWhile [w!"and", w!"now", w!"finally", w!"hence", w!"thus", w!"therefore", w!"so"].contains
      match ws with
      | [a, v, d, k] => (a == w!"this" && [w!"proves", w!"shows", w!"establishes", w!"gives"].contains v && d == w!"the" && wProvenThings.contains k) ||
          (a == w!"the" && wProvenThings.contains v && d == w!"is" && (k == w!"proved" || k == w!"proven"))
      | [a, k, v] => (a == w!"the" && wProvenThings.contains k && v == w!"follows") || (a == w!"we" && k == w!"are" && v == w!"done") ||
          (a == w!"q" && k == w!"e" && v == w!"d")
      | [q] => q == w!"qed"
      | _ => false

/-- At the end of a proof: a last sentence that only says that the theorem is proved organizes the proof, as a heading does. -/
def St.closed (s : St) : St :=
  match s.out with
  | x :: out => if s.ctx.kind == .proof && x.ctx.env == s.ctx.env && saysProved x.toks then
      { s with out := { x with toks := ⟨.cmd w!"@paraheading", x.start, false⟩ :: x.toks.filter fun p => match p.tok with | .word _ | .punct _ => true | _ => false } :: out }
    else s
  | [] => s

/-- The end of a proof that has no environment. -/
def St.endHand (s : St) : St := { (flush s).settle.closed with ctx := { sec := s.sec }, items := [], heads := [] }

/-- A sentence is complete: `This completes the proof.` ends a proof that has no environment. -/
def St.over (s : St) : St := if s.handProof && (s.out.head?.any fun x => endsProof x.toks) then s.endHand else s

/-- Whether a sentence begins with the heading of a result that has no environment, `\textbf{Theorem 2.}`, `{\bf Lemma 3 (Growth).}`: a proof behind it is not
that of the last environment. -/
def handResult (ts : List PTok) : Bool :=
  match (match ts with | ⟨.cmd _, _, _⟩ :: r => r | _ => ts) with
  | ⟨.word w, _, false⟩ :: r =>
    [w!"Theorem", w!"Lemma", w!"Proposition", w!"Corollary", w!"Claim", w!"THEOREM", w!"LEMMA", w!"PROPOSITION", w!"COROLLARY", w!"CLAIM"].contains w &&
    -- (`2`, `2.1`, `A`)
    let number (p : PTok) : Bool := match p.tok with | .word n => n.all Lex.isDigit || (n.length == 1 && n.all isUpper) | _ => false
    let behind : List PTok := match r with
      | a :: d :: b :: r' => if number a && d.tok == Tok.punct 46 && number b then r' else if number a then d :: b :: r' else r
      | a :: r' => if number a then r' else r
      | [] => []
    -- (`Lemma 3 (Growth).`, `Lemma 3 (Growth) Let …`, not `Lemma 3 (b) shows …`)
    let stops (p : PTok) : Bool := p.tok == Tok.punct 46 || p.tok == Tok.punct 58
    behind.head?.any fun (p : PTok) => stops p || (p.tok == Tok.punct 40 && ((behind.dropWhile fun (q : PTok) => q.tok != Tok.punct 41).drop 1).head?.any fun (q : PTok) =>
      stops q || match q.tok with | .word (c :: _) => isUpper c | _ => false)
  | _ => false

/-- Before the heading of a result that has no environment. -/
def St.byHand (s : St) : St := { (if s.handProof then s.endHand else s) with lastResult := [] }

/-- Whether such a heading may stand here. -/
def St.free (s : St) : Bool := s.cur.isEmpty && (s.ctx.kind == .text || s.handProof)

/-- The label `l` in an item: it names the item, also the sentences of it that stand before the label (`\item $x^2\ge0$. \label{i}`). -/
def St.label (s : St) (l : Codes) : St :=
  match s.items.head? with
  | none | some 0 => s
  | some i =>
    { s with
      labels := s.labels ++ [(i, l)]
      out := s.out.map fun t => if t.ctx.items.contains i then { t with ctx := { t.ctx with itemLabels := t.ctx.itemLabels ++ [l] } } else t }

def labelOf : List PTok → Codes × List PTok
  | t :: ts =>
    match t.tok with
    | .ref .label l => (l, ts.dropWhile fun p => match p.tok with
      | .ref .label _ => true
      | _ => false)
    | _ => ([], t :: ts)
  | [] => ([], [])

/-- The result that a proof's title names (`Proof of Theorem~\ref{l}`, `Proof of \cref{l}`,
`Proof of \autoref{l}`): the first reference of the title. A reference that prints the kind of
what it refers to (`\cref`, `\Cref`, `\autoref`, lexed as `\eqref` is) names a result only if
its label is one of a result before it (`labels`); else it names an equation, and the proof is
of the result before it. -/
def proofTarget (labels : List Codes) : List PTok → Codes
  | [] => []
  | t :: ts => match t.tok with
    | .ref .ref l => l
    | .ref .eqref l => if labels.contains l then l else proofTarget labels ts
    | _ => proofTarget labels ts

/-- Whether a centered part of the text belongs to the sentence around it, as a display does: it has a formula, or stands in a result or a proof and has a
word. A centered table or drawing does not. -/
def centered (inText : Bool) (ts : List PTok) : Bool :=
  let body := ts.takeWhile fun p => p.tok != .finish w!"center"
  (body.any fun p => p.math || (!inText && match p.tok with | .word _ => true | _ => false)) &&
  body.all fun p => match p.tok with | .begin e => p.math || Lex.wDisplayEnvs.contains e || Lex.wListEnvs.contains e | _ => true

def go : Nat → List PTok → St → St
  | 0, _, s => s
  | _ + 1, [], s => s
  | f + 1, t :: ts, s =>
    if s.skipDepth > 0 then
      match t.tok with
      | .begin e => if wSkipEnvs.contains e then go f ts { s with skipDepth := s.skipDepth + 1 } else go f ts s
      | .finish e => if wSkipEnvs.contains e then go f ts { s with skipDepth := s.skipDepth - 1 } else go f ts s
      | _ => go f ts s
    else
    match t.tok with
    | .begin e =>
      if e == w!"@proofhand" then
        -- (in a result or a proof, the heading of a part of it)
        if s.ctx.kind != .text && !s.secProof then go f ts s else
        let s := if s.handProof then s.endHand else flush s
        let title := ts.takeWhile (·.tok != .finish w!"@proofhand")
        let (target, titled) := match proofTarget s.resultLabels title with
          | [] => (s.nextProved, !s.secTarget.isEmpty && s.proved)
          | l => (l, true)
        let n := s.envCount + 1
        let c : Context := { kind := .proof, env := n, label := handProofLabel, proves := target, sec := s.sec, titled, headings := (headingPlace title ts).toList }
        go f (ts.drop (title.length + 1)) { s with ctx := c, envCount := n, proved := s.proved || target == s.lastResult, heads := [], items := [] }
      else if e == w!"center" && centered (s.ctx.kind == .text) ts then go f ts s
      else if wSkipEnvs.contains e then go f ts { flush s with skipDepth := 1 }
      else if wResults.contains e || e == wNotion then
        let s := flush s
        let (title, rest) := skipTitle ts
        let (lab, rest) := labelOf rest
        let n := s.envCount + 1
        let quoted := title.any fun p => match p.tok with | .ref .cite _ => true | _ => false
        -- (a paragraph of the notions block is a definition)
        let isNotion : Bool := e == wNotion
        let name : Codes := if isNotion then w!"definition" else e
        let again := !lab.isEmpty && s.resultLabels.contains lab
        let c : Context := { kind := .result name, env := n, label := lab, sec := s.sec, quoted, notions := isNotion, again, headings := (headingPlace title ts).toList }
        -- (a proof after it proves this result, also where the result has no label)
        let labels := if lab.isEmpty then s.resultLabels else lab :: s.resultLabels
        go f rest { s with ctx := c, envCount := n, lastResult := c.key, resultLabels := labels, heads := [],
                           proved := s.proved && !wProved.contains name }
      else if e == wAssumption && s.ctx.kind == .text then
        let s := flush s
        let (title, rest) := skipTitle ts
        let (lab, rest) := labelOf rest
        go f rest { s with ctx := { sec := s.sec, label := lab, headings := (headingPlace title ts).toList }, heads := [] }
      else if e == w!"@proofsec" then
        let s := flush s
        let (target, rest, titled) := match ts with
          | ⟨.ref .ref l, _, _⟩ :: r => (l, r, true)
          | r => (s.lastResult, r, false)
        let n := s.envCount + 1
        let c : Context := { kind := .proof, env := n, label := secProofLabel, proves := target, sec := s.sec, titled }
        go f rest { s with ctx := c, envCount := n, secTarget := target, proved := true }
      else if e == w!"proof" then
        let s := flush s
        let (title, rest) := skipTitle ts
        let (target, titled) := match proofTarget s.resultLabels title with
          | [] => (s.nextProved, !s.secTarget.isEmpty && s.proved)
          | l => (l, true)
        let n := s.envCount + 1
        let c : Context := { kind := .proof, env := n, proves := target, sec := s.sec, titled, headings := (headingPlace title ts).toList }
        go f rest { s with ctx := c, envCount := n, proved := s.proved || target == s.lastResult, heads := [] }
      else if Lex.wDisplayEnvs.contains e then
        -- the display joins the current sentence; a final period ends it
        match displayEnd e ts 0 with
        | some i =>
          let body := ts.take i
          let closer := ts[i]?.getD default
          let rest := ts.drop (i + 1)
          -- (`x>1.\qedhere`)
          let marked : Bool := body.any isEndMark
          let body := if marked then body.filter (!isEndMark ·) else body
          let last := body.reverse.find? (fun p => match p.tok with
            | .finish _ | .rbrace | .csym 92 | .ref .label _ => false | _ => true)
          -- (also the period of `\text{otherwise.}` in the last row of a `cases`)
          let ends : Bool := match last with | some p => p.tok == .msym 46 || p.tok == .punct 46 | none => false
          -- a display of a drawing or a diagram (`\[\begin{tikzcd}…\end{tikzcd}\]`), whose
          -- code the lexer skips, has nothing but its punctuation: not a part of the sentence
          let drawing : Bool := body.all fun p => match p.tok with
            | .ref .label _ | .msym 46 | .msym 44 | .punct 46 | .punct 44 => true | _ => false
          let s := if drawing then s else { s with cur := closer :: (body.reverse ++ (t :: s.cur)) }
          if marked && s.handProof then go f rest s.endHand else
          if ends && !s.tfae then go f rest (flush s) else go f rest s
        | none => go f ts { s with cur := t :: s.cur }
      else if Lex.wListEnvs.contains e && (tfaeIntro s.cur || listIntro (dropColon s.cur)) then
        go f ts { s with cur := t :: dropColon s.cur, tfae := true, parts := if tfaeIntro s.cur then none else some [] }
      -- a list: its items are numbered, for the cases of a proof
      else if Lex.wListEnvs.contains e then go f ts { flush s with items := 0 :: s.items }
      else go f ts (flush s)
    | .finish e =>
      if e == w!"@proofhand" then go f ts s else
      if s.tfae && Lex.wListEnvs.contains e then
        go f ts { flush { s with cur := t :: s.cur } with tfae := false }
      else if wResults.contains e || e == w!"proof" || e == wNotion || (e == wAssumption && s.ctx.kind == .text) then
        let c : Context := { sec := s.sec }
        go f ts { (flush s).settle.closed with ctx := c, items := [], heads := [] }
      else if Lex.wListEnvs.contains e then go f ts { (flush s).settle with items := s.items.drop 1, heads := [] }
      else if e == w!"center" then go f ts s
      else go f ts (flush s)
    | .par => if s.tfae then go f ts s else go f ts (flush s)
    | .mopen =>
      match (if s.tfae then none else endSymbol s.cur ts) with
      | some rest => go f rest (if s.handProof then s.endHand else s)
      | none => go f ts { s with cur := t :: s.cur }
    | .cmd n =>
      -- (`\qed`, `\qed.`)
      if Lex.wEndMarks.contains n then
        let rest := match ts with | ⟨.punct 46, _, _⟩ :: r => if s.cur.isEmpty then r else ts | _ => ts
        if s.handProof && !s.tfae then go f (match rest with | ⟨.punct 46, _, _⟩ :: r => r | _ => rest) s.endHand else go f rest s
      -- (`\hfill\rule{2mm}{2mm}`)
      else if n == w!"rule" && s.handProof then go f (ts.dropWhile fun p => match p.tok with | .word _ | .punct _ => true | _ => false) s.endHand else
      let s := if s.secTarget.isEmpty || !([w!"section", w!"section*", w!"subsection", w!"subsubsection", w!"paragraph", w!"appendix"].contains n)
        then s else { s with secTarget := [] }
      if n == w!"section" || n == w!"section*" then
        let c : Context := { sec := s.sec + 1 }
        go f ts { flush s with sec := s.sec + 1, ctx := c }
      else if s.secProof && (n == w!"subsection" || n == w!"subsubsection" || n == w!"paragraph" || n == w!"appendix") then
        let c : Context := { sec := s.sec }
        go f ts { flush s with ctx := c }
      else if s.tfae && n == w!"item" then go f ts { s with cur := t :: s.cur, parts := s.parts.map (· ++ [[]]) }
      else if n == w!"item" then
        let ts := if s.ctx.kind == .proof then dropIfLabel ts else ts
        let s := (flush s).settle
        -- (an item of a list the segmenter knows: only its end is seen)
        if s.items.isEmpty then go f ts s
        else go f ts { s with items := (s.itemCount + 1) :: s.items.drop 1, itemCount := s.itemCount + 1, heads := [] }
      -- (`\item \emph{…`)
      else if n == w!"@heading" then
        match headingUse (s.ctx.kind == .proof) s.tfae t ts with
        -- (in the list of a sentence no sentence of its own begins here, `flush`)
        | .heading => go f ts { s with cur := t :: s.cur, heads := if s.tfae then s.heads ++ headingSaid t ts else s.heads }
        | .words => go f ts s
        | .title rest => go f rest s
        | .unclear => go f ts { s with cur := t :: t :: s.cur }
      else if n == w!"subsection" || n == w!"subsubsection" || n == w!"appendix" then
        go f ts (flush s)
      -- (`{\bf Theorem 2.} …`)
      else if s.free && handResult (t :: ts) then go f ts { s.byHand with cur := [t] }
      else go f ts { s with cur := t :: s.cur }
    | .word _ => if s.free && handResult (t :: ts) then go f ts { s.byHand with cur := [t] } else go f ts { s with cur := t :: s.cur }
    | .mclose =>
      match s.cur with
      | dot :: rest =>
        if dot.tok == .msym 46 && !s.tfae && endsAfter (if s.items.isEmpty then ts else ts.dropWhile isLabel) &&
            !(rest.head?.any fun p => p.tok == .msym 46) then
          let period := { t with tok := Tok.punct 46, math := false }
          go f ts (flush { s with cur := period :: t :: rest }).over
        else go f ts { s with cur := t :: s.cur }
      | [] => go f ts { s with cur := [t] }
    | .punct 46 =>
      if !t.math && !s.tfae && listIntroPeriod s.cur ts then
        go f ts { s with cur := { t with tok := .punct 58 } :: s.cur }
      else if !t.math && !s.tfae && endsAfter (if s.items.isEmpty then ts else ts.dropWhile isLabel) && !abbrevBefore s.cur &&
          !abbrevAndFormula s.cur ts && !followingIntro s.cur then
        go f ts (flush { s with cur := t :: s.cur }).over
      else go f ts { s with cur := t :: s.cur }
    -- (a question ends as a sentence does. No form reads one: it claims nothing)
    | .punct 63 =>
      if !t.math && !s.tfae && endsAfter ts then go f ts (flush { s with cur := t :: s.cur })
      else go f ts { s with cur := t :: s.cur }
    | .ref .label l =>
      -- (a label in an item names the item, and is no part of the sentence)
      if t.math then go f ts { s with cur := t :: s.cur } else
      if s.tfae then
        match s.parts with
        | some ls => go f ts { s with parts := some (match ls.reverse with | [] :: r => (l :: r).reverse | _ => ls) }
        | none => go f ts { s with cur := t :: s.cur }
      else if s.items.isEmpty || s.items.head? == some 0 then go f ts { s with cur := t :: s.cur }
      else go f ts (s.label l)
    | _ => go f ts { s with cur := t :: s.cur }

end Segment

namespace Spaces

/-- Commands of a formula that are a wide space, `\quad`. -/
def wide : List Codes := [w!"quad", w!"qquad", w!"hspace", w!"hfill", w!"hfil"]

/-- Commands of a formula that print nothing, or a thin space. -/
def nothing : List Codes := [w!"vspace", w!"allowbreak", w!"nobreak", w!"linebreak", w!"nolinebreak", w!"displaybreak", w!"goodbreak", w!"newline", w!"footnotemark", w!"null", w!"relax",
  w!"enspace", w!"enskip", w!"thinspace", w!"medspace", w!"thickspace", w!"negthinspace", w!"negmedspace", w!"negthickspace", w!"smallskip", w!"medskip", w!"bigskip"]

/-- A group in braces at the head of the tokens, without its braces, and what follows it. -/
def group (ts : List PTok) : Option (List PTok × List PTok) :=
  let rec close : Nat → List PTok → List PTok → Option (List PTok × List PTok)
    | _, _, [] => none
    | d, acc, u :: us =>
      if u.tok == .rbrace then (match d with | 0 => some (acc.reverse, us) | d + 1 => close d (u :: acc) us)
      else close (if u.tok == .lbrace then d + 1 else d) (u :: acc) us
  match ts with
  | t :: rest => if t.tok == .lbrace then close 0 [] rest else none
  | [] => none

/-- Commands for a counter, each with the number of its arguments, as in `\newcommand{\numberthis}{\addtocounter{equation}{1}\tag{\theequation}}`: they print nothing. -/
def counters : List (Codes × Nat) := [(w!"addtocounter", 2), (w!"setcounter", 2), (w!"stepcounter", 1), (w!"refstepcounter", 1)]

/-- What follows the first groups in braces. -/
def behindGroups : Nat → List PTok → List PTok
  | 0, ts => ts
  | k + 1, ts => match group ts with | some (_, r) => behindGroups k r | none => ts

/-- What follows an invisible rule, `\rule{0pt}{2ex}`, `\rule[-1ex]{0pt}{2ex}`, which only makes a line higher. A rule with a width is printed. -/
def behindRule (ts : List PTok) : Option (List PTok) :=
  let ts := if ts.head?.any (·.tok == .msym 91) then (match ts.dropWhile (·.tok != .msym 93) with | _ :: r => r | [] => ts) else ts
  match ts with
  | a :: b :: c :: _ => if a.tok == .lbrace && b.tok == .mnum 0 && !(c.tok == .msym 46) then some (behindGroups 2 ts) else none
  | _ => none

/-- What follows the star and the length of `\hspace*{1cm}` (the lexer drops the length of `\hspace{1cm}`), or the number of `\footnotemark[1]`. -/
def behind (ts : List PTok) : List PTok := match ts with
  | t :: rest =>
    if t.tok == .msym 42 then ((group rest).map (·.2)).getD rest
    else if t.tok == .msym 91 then (match rest.dropWhile (·.tok != .msym 93) with | _ :: r => r | [] => ts) else ts
  | [] => []

/-- The words of a box that begins or ends with a space, `\text{\quad and \quad}`, which the lexer has read letter by letter: with the spaces in front of them and behind them. None where the box
has something else. -/
def words (g : List PTok) : Option (List PTok × List PTok × List PTok) :=
  let space (p : PTok) : Bool := match p.tok with | .cmd n => wide.contains n | _ => false
  let front := g.takeWhile space
  let rest := g.drop front.length
  let back := rest.reverse.takeWhile space
  let mid := (rest.take (rest.length - back.length)).filter (!space ·)
  let letter (p : PTok) : Option Nat := match p.tok with | .mvar c => if Lex.isLetter c then some c else none | _ => none
  if mid.isEmpty || !mid.all (letter · |>.isSome) then none else
  -- (letters side by side are one word)
  let ws : List (Nat × Nat × Codes) := mid.foldr (fun p acc => match letter p, acc with
    | some c, (at', stop, w) :: rest => if at' == p.pos + 1 then (p.pos, stop, c :: w) :: rest else (p.pos, p.pos, [c]) :: (at', stop, w) :: rest
    | some c, [] => [(p.pos, p.pos, [c])]
    | none, acc => acc) []
  some (front, ws.map fun (at', _, w) => ⟨.word w, at', true⟩, back)

/-- The length of a token in the text. -/
def length (p : PTok) : Nat := match p.tok with
  | .cmd n => n.length + 1
  | .mnum n => (Nat.toDigits 10 n).length
  | _ => 1

/-- The tokens of a formula with `\quad` for `\hspace{1cm}`, `\hspace*{1cm}` and `\hfill`, without `\vspace{1ex}`, `\allowbreak` and the like, with the words of `\text{\quad and \quad}`, and without
the number that `\tag*{(5)}` prints, of which the lexer leaves `*{(5)}`. Another `\tag*{…}` becomes a command that nothing reads. -/
def go : Nat → Option PTok → List PTok → List PTok
  | 0, _, ts => ts
  | _, _, [] => []
  | f + 1, last, p :: ts =>
    if !p.math then p :: go f none ts else
    match p.tok with
    | .cmd n =>
      if n == w!"hspace" || n == w!"hfill" || n == w!"hfil" then
        -- (at the end of a formula nothing)
        if (behind ts).head?.any (·.tok == .mclose) then go f none (behind ts) else ⟨.cmd w!"quad", p.pos, true⟩ :: go f none (behind ts)
      else if nothing.contains n then go f last (behind ts)
      else if let some k := counters.lookup n then go f last (behindGroups k ts)
      else if let some r := (if n == w!"rule" then behindRule ts else none) then go f last r
      else if n == w!"text" || n == w!"mbox" then
        match (group ts).bind fun (g, r) => (words (go f none g)).map (·, r) with
        | some ((front, ws, back), r) => front ++ ⟨.cmd w!"text", p.pos, true⟩ :: ⟨.lbrace, p.pos, true⟩ :: ws ++ ⟨.rbrace, p.pos, true⟩ :: back ++ go f none r
        | none => p :: go f (some p) ts
      else p :: go f (some p) ts
    | .msym 42 =>
      let tag : Option (List PTok × List PTok) := (group ts).filter fun (_, r) =>
        last.any (fun q => q.pos + length q + 4 ≤ p.pos) && r.head?.all fun t => match t.tok with
          | .finish _ | .mclose | .csym 92 | .msym 44 | .msym 46 | .msym 59 => true
          | _ => false
      match tag with
      | some (g, r) => if g.head?.any (·.tok == .msym 40) && g.getLast?.any (·.tok == .msym 41) then go f none r else ⟨.cmd w!"tag*", p.pos, true⟩ :: go f none r
      | none => p :: go f (some p) ts
    | _ => p :: go f (some p) ts

/-- The tokens of a block with these spaces (`go`). -/
def plain (ts : List PTok) : List PTok :=
  if ts.any fun p => p.math && (match p.tok with | .cmd n => n == w!"text" || n == w!"mbox" || n == w!"hspace" || n == w!"hfill" || n == w!"hfil" || nothing.contains n || n == w!"rule" || (counters.lookup n).isSome | .msym 42 => true | _ => false)
  then go (ts.length + 1) none ts else ts

end Spaces

/-- Segment the tokens of one paragraph block (at offset `base`), continuing the
state of the previous blocks: the sentences completed in the block, and the state
for the next block (a sentence may continue into it). -/
def segBlock (base : Nat) (toks : List PTok) (s : Segment.St) : List Sentence × Segment.St :=
  let toks := (Spaces.plain toks).map (PTok.shift base)
  let s' := Segment.go (toks.length + 1) toks { s with out := [] }
  (s'.out.reverse, { s' with out := [] })

/-- The sentence left unfinished at the end of the document. -/
def segFinish (s : Segment.St) : List Sentence :=
  (Segment.flush { s with out := [] }).out.reverse

end Leanify
