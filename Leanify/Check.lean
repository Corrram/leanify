import Leanify.Render
import Leanify.Library.Fields

/-! # Checking an article quickly

`checkArticle` runs the compiler natively on an article file and reports, in the
`file:line:col: severity: message` format of editors, every sentence that did not
compile and (optionally) every sentence of a result or proof that has no
mathematical reading. It is the fast feedback loop while writing: it certifies
nothing. The kernel-checked compilation is `#leanify_article`. -/

namespace Leanify

/-- The version of Leanify (of the Lean package and of `leanify.sty`). A reading is
the reading of a version: reports and the PDF name it. -/
def version : String := "0.16.0"

/-- Sources printed with a result sentence do not name Lean premises. -/
def Doc.sourceKeys (d : Doc) (i : Nat) : List String :=
  ((d.attributions.lookup i).getD []).map Codes.toString

def Doc.attributionJson (d : Doc) (i : Nat) : List (String × Lean.Json) :=
  match d.sourceKeys i with
  | [] => []
  | keys => [("attribution", Lean.toJson keys)]

/-- The text of a file. An article that is not UTF-8 (an older source in Latin-1) is read
byte by byte, so that its formulas, which are ASCII, are read all the same. -/
def readText (path : System.FilePath) : IO String := do
  let b ← IO.FS.readBinFile path
  match String.fromUTF8? b with
  | some s => pure s
  | none => pure (String.ofList (b.toList.map fun c => Char.ofNat c.toNat))

/-- The file contents as lines of code points (CRLF normalized). -/
def readLines (path : System.FilePath) : IO (List (List Nat)) := do
  let s ← readText path
  let s := s.replace "\r\n" "\n"
  let lines := s.splitOn "\n"
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  pure (lines.map fun l => l.toList.map Char.toNat)


/-! ### The files an article inputs

An article is often several files: `\input{sections/intro}`, `\include{proofs}`,
`\subfile{appendix}`, and macros in a local package. The quick check reads them
where they are input, as TeX does, and reports every finding at its own file and
line. Only `.tex` files and the article's own `.sty` files are read: a drawing or a
table that is input is layout. -/

/-- The first `\input{f}`, `\include{f}` or `\subfile{f}` of a line, outside a comment:
the text before it, the file name and the text after it. -/
def inputUse (l : List Char) : Option (List Char × String × List Char) :=
  let rec go : Nat → List Char → List Char → Option (List Char × String × List Char)
    | 0, _, _ => none
    | _ + 1, _, [] => none
    | f + 1, before, c :: cs =>
      if c == '%' then none
      else if c == '\\' then
        let name := cs.takeWhile Char.isAlpha
        let rest := cs.dropWhile Char.isAlpha
        if name.isEmpty then go f ((cs.take 1).reverse ++ c :: before) (cs.drop 1)
        else if ["input", "include", "subfile"].contains (String.ofList name) then
          match rest.dropWhile (· == ' ') with
          | '{' :: r =>
            match r.dropWhile (· != '}') with
            | '}' :: after =>
              some (before.reverse, String.ofList ((r.takeWhile (· != '}')).filter (· != ' ')), after)
            | _ => none
          | _ => go f (name.reverse ++ c :: before) rest
        else go f (name.reverse ++ c :: before) rest
      else go f (c :: before) cs
  go (l.length + 1) [] l

/-- The packages a line loads with `\usepackage` (outside a comment). -/
def packagesOf (l : List Char) : List String :=
  let l := l.dropWhile (· == ' ')
  if l.take 11 != "\\usepackage".toList then [] else
  let r := l.drop 11
  let r := match r with
    | '[' :: r' => (r'.dropWhile (· != ']')).drop 1
    | _ => r
  match r with
  | '{' :: r' =>
    ((String.ofList (r'.takeWhile (· != '}'))).splitOn ",").map fun n =>
      String.ofList (n.toList.filter (· != ' '))
  | _ => []

/-- An article as the compiler reads it: its lines with the files it inputs in
their places, and where each line comes from. -/
structure SourceFiles where
  lines : Array (List Nat) := #[]
  /-- The file and the line in it of each line. -/
  origin : Array (String × Nat) := #[]
  /-- The files read besides the article. -/
  inputs : Array String := #[]
  /-- Files that are input and were not read (not found, or not a `.tex` file). -/
  skipped : Array String := #[]

def SourceFiles.push (s : SourceFiles) (l : List Char) (file : String) (n : Nat) : SourceFiles :=
  { s with lines := s.lines.push (l.map Char.toNat), origin := s.origin.push (file, n) }

/-- The lines of a file, numbered from 1 (CRLF normalized); of a file that is a
document of its own, the lines of its body. -/
def numberedLines (path : System.FilePath) (body : Bool) : IO (List (List Char × Nat)) := do
  let s ← readText path
  let lines := (s.replace "\r\n" "\n").splitOn "\n"
  let lines := if lines.getLast? == some "" then lines.dropLast else lines
  let ls := (lines.map String.toList).zipIdx.map fun (l, i) => (l, i + 1)
  let isBegin (l : List Char) := l.take 16 == "\\begin{document}".toList
  let isEnd (l : List Char) := l.take 14 == "\\end{document}".toList
  if body && ls.any (isBegin ·.1) then
    pure (((ls.dropWhile (!isBegin ·.1)).drop 1).takeWhile (!isEnd ·.1))
  else pure ls

/-- Read a file into the source, following what it inputs (`shown` is the file's
path as findings print it). -/
partial def readInto (dir : Option System.FilePath) (path : System.FilePath) (shown : String) (body : Bool)
    (depth : Nat) (acc : SourceFiles) : IO SourceFiles := do
  let mut acc := acc
  -- a file of the article's folder, and its path as findings print it (with `/` on
  -- every system, so that the output of the check does not depend on the system)
  let inDir (f : System.FilePath) : System.FilePath := match dir with
    | some d => d / f
    | none => f
  let shownIn (f : String) : String := match dir with
    | some d => s!"{d}/{f}"
    | none => f
  for (l, n) in ← numberedLines path body do
    -- the rest of the line, after an input in it
    let mut rest := l
    let mut whole := true
    let mut fuel := 8
    while fuel > 0 do
      fuel := fuel - 1
      match (if depth < 8 then inputUse rest else none) with
      | some (before, name, after) =>
        let file : System.FilePath := if (System.FilePath.mk name).extension.isNone then name ++ ".tex" else name
        if file.extension == some "tex" && (← (inDir file).pathExists) then
          unless before.all Char.isWhitespace do acc := acc.push before shown n
          let inner := shownIn file.toString
          acc := { acc with inputs := if acc.inputs.contains inner then acc.inputs else acc.inputs.push inner }
          acc ← readInto dir (inDir file) inner true (depth + 1) acc
          rest := after
          whole := false
        else
          -- (`\input{sections/#1}` in a macro of the preamble names no file)
          unless name.contains '#' do
            acc := { acc with skipped := if acc.skipped.contains name then acc.skipped else acc.skipped.push name }
          fuel := 0
      | none => fuel := 0
    if whole || !(rest.all Char.isWhitespace) then acc := acc.push rest shown n
    -- the article's own packages: their macros are the article's
    if !body && depth < 8 then
      for pkg in packagesOf l do
        let file := inDir (pkg ++ ".sty")
        if pkg != "leanify" && (← file.pathExists) then
          let inner := shownIn (pkg ++ ".sty")
          acc := { acc with inputs := if acc.inputs.contains inner then acc.inputs else acc.inputs.push inner }
          acc ← readInto dir file inner false (depth + 1) acc
  pure acc

/-- The article at `path` with the files it inputs. -/
def readSource (path : System.FilePath) : IO SourceFiles :=
  let dir := path.parent.filter fun p => !p.toString.isEmpty
  readInto dir path path.toString false 0 {}

def errMessage (e : Err) : String :=
  let d := Codes.toString e.detail
  let what := if e.code == E.undefined then "undefined symbol"
    else if e.code == E.type then "type mismatch"
    else if e.code == E.unsupported then "unsupported construction"
    else if e.code == E.noun then "unknown noun"
    else if e.code == E.label then "no statement with this label is read before this sentence"
    else if e.code == E.free then "unbound variable"
    else if e.code == E.redefined then "symbol defined twice"
    else if e.code == E.referent then "no referent"
    else if e.code == E.shadow then "variable shadows a definition"
    else if e.code == E.ambiguous then "ambiguous phrase"
    else if e.code == E.dependence then "unknown dependence"
    else if e.isFinding || e.code == E.nounWords then "not read"
    else s!"error {e.code}"
  if d.isEmpty then what else s!"{what}: {d}"

/-- Greek letters: names of variables, not notation. -/
def greekNames : List String := Math.greekNames.map Codes.toString

/-- Commands of formulas that the grammar reads itself (relations, operations,
fonts, accents, spacing). Any other command is a symbol: defined in the article
or by its vocabulary, or else unknown. -/
def structuralCmds : List String :=
  ["le", "leq", "ge", "geq", "in", "coloneqq", "neq", "ne", "frac", "tfrac", "dfrac", "sqrt",
   "min", "max", "int", "hat", "widehat", "cdot", "to", "mapsto", "longmapsto", "times", "top",
   "perp", "cup", "cap", "approx", "ldots", "quad", "qquad", "pm", "mp", "infty",
   "text", "mathcal", "mathbb", "mathbf", "mathrm", "operatorname", "mathit", "mathsf", "mathfrak", "mathscr", "mathtt", "boldsymbol", "bm", "overline", "bar",
   "tilde", "underline", "check", "sup", "inf", "sum", "prod", "circ", "exp", "log", "ln", "sin", "cos", "tan", "pi",
   "emptyset", "varnothing", "setminus", "notin", "forall", "exists", "neg", "lnot", "land", "lor",
   "wedge", "vee", "lfloor", "rfloor", "lceil", "rceil", "lim", "binom", "tbinom", "dbinom", "Rightarrow", "implies", "Longrightarrow", "iff", "Leftrightarrow", "Longleftrightarrow", "subseteq", "subseteqq", "supseteq", "supseteqq",
   "mid", "nmid", "divides", "equiv", "pmod", "bmod", "mod", "gcd", "dot", "ddot", "breve", "acute",
   "grave", "vec", "mathring", "widetilde", "widecheck", "overrightarrow", "substack", "#", "ll", "gg", "asymp",
   "limsup", "liminf", "cdots", "dots", "sim"]

/-- Commands that the formula grammar reads besides `structuralCmds`: named functions
(`Math.wFunctions`) are added where they are used. -/
def parserCmds : List String :=
  ["ast", "nabla", "Vert", "lVert", "rVert", "langle", "rangle", "otimes", "div", "uparrow", "downarrow", "perp",
   "cases", "aligned", "gathered", "split", "subsetneq", "subsetneqq", "supsetneq", "supsetneqq", "varsubsetneq",
   "varsubsetneqq", "varsupsetneq", "varsupsetneqq", "binom", "notin"]

/-- A symbol written as a command that is not a variable name (a Greek letter):
notation the article or its vocabulary must define. -/
def isNotation (d : String) : Bool :=
  match d.toList with
  | '\\' :: r => !greekNames.contains (String.ofList (r.takeWhile Char.isAlpha))
  | _ => false

/-- What stopped a sentence, in a few words. -/
def failedMessage (e : Err) : String :=
  let d := Codes.toString e.detail
  if e.code == E.undefined && !d.isEmpty then
    if d == "\\subset" || d == "\\supset" then
      s!"{d} is ambiguous (inclusion or strict inclusion): write \\subseteq or \\subsetneq, or state the convention (We write $A\\subset B$ if $A\\subseteq B$.)"
    -- (dots that `Math.pattern` does not read)
    else if (Math.wDots.map fun n => "\\" ++ Codes.toString n).contains d then
      s!"{d}: the terms beside the dots do not show which terms are left out. They are read where the terms before the dots are the first values of one general term, up to the last term ($x_1+x_2+\\cdots+x_n$, $1+4+9+\\cdots+n^2$, $\\\{x_1,\\dots,x_n\\}$): write the term with its index ($\\sum_\{i=1}^\{n} a_i$, $\\\{a_i : 1\\le i\\le n\\}$)"
    -- (dots between the terms of a maximum)
    else if d == "\\max\\dots" || d == "\\min\\dots" then
      let op := (d.dropEnd 5).toString
      s!"\\dots: the terms of a maximum or a minimum are not read from a list with dots: write them with their index (${op}_\{1\\le i\\le n}x_i$ for ${op}\\\{x_1,\\dots,x_n\\}$)"
    -- (`x^+`: a letter with a sign above it)
    else if d.endsWith "^+" || d.endsWith "^-" || d.endsWith "^*" then
      s!"{d} is not defined: a letter with a sign above it is a name of its own. Say first what it is (We write $x^+$ for $\\max\\\{x,0\\}$.)"
    -- (a set of numbers that the grammar has, in a formula where it does not read one)
    else if ["\\mathbb{R}", "\\mathbb{N}", "\\mathbb{Z}", "\\mathbb{Q}"].contains d then
      s!"{d} is not read at this place of the formula"
    else if d == "\\mathbb{C}" then
      s!"{d} is not read at this place of the formula: the field complex of the vocabulary has it (\\usepackage[vocab=complex]\{leanify})"
    else if isNotation d then
      -- (a field of the vocabulary that reads the symbol is named)
      match Fields.all.find? (fun (_, V) => V.symbols.any (·.sym == e.detail)) with
      | some (f, _) => s!"unknown notation {d}: the field {f} of the vocabulary reads it (\\usepackage[vocab={f}]\{leanify})" ++
          (if d == "\\deg" then "; the degree of a vertex is written in words (the degree of $v$ in $G$)" else "")
      | none => s!"unknown notation {d}"
    else s!"{d} is not defined"
  else if e.code == E.noun && !d.isEmpty then
    -- (a field of the vocabulary that has the noun is named, also when words follow the
    -- noun: `a copula with $R(C)=r$`)
    let ws := (e.detail.splitOn 32).filter (!·.isEmpty)
    match Fields.all.findSome? (fun (f, V) =>
        let (h, noun, rest) := Compile.knownHead V [] ws
        if noun && !h.isEmpty then some (f, h, rest.isEmpty) else none) with
    | some (f, _, true) => s!"unknown noun: {d}: the field {f} of the vocabulary has it (\\usepackage[vocab={f}]\{leanify})"
    | some (f, h, false) =>
      let noun := String.intercalate " " (h.map Codes.toString)
      s!"unknown noun: {d}: the field {f} of the vocabulary has the noun \"{noun}\" (\\usepackage[vocab={f}]\{leanify})"
    | none =>
      -- (an adjective of a field before a noun of the core vocabulary, `even integer`)
      let ph (xs : List Codes) : Phrase := xs.map PItem.w
      let field : Option String := match ws with
        | w :: rest@(_ :: _) => (Vocab.core.nouns.find? fun n => n.sing == ph rest || n.plural == ph rest).bind fun n =>
          (Fields.all.find? fun (_, V) => V.mods.any fun m => m.prenominal && m.phrase == ph [w] && m.ty == n.ty).map (·.1)
        | _ => none
      match field with
      | some f => s!"unknown noun: {d}: the field {f} of the vocabulary has it (\\usepackage[vocab={f}]\{leanify})"
      | none => errMessage e
  else if e.code == E.referent && d.isEmpty then
    "no referent: the sentence is about something that a sentence before it says (a bound, a maximum, a constant), and none that is read says it"
  else if e.code == E.type && d.startsWith "\"" && (d.splitOn "\" with the complement $").length == 2 then
    -- (a noun with a complement of another kind, `a subset of $\mathbb{R}$` where the noun
    -- is one of the subsets of a type that a sentence binds: a field of the vocabulary that
    -- has the noun for a set of numbers is named)
    let noun := ((d.drop 1).takeWhile (· != '"')).toString
    let ws := (noun.splitOn " ").map Codes.ofString
    let numbers := (d.splitOn ": a set of numbers where").length == 2
    let field := if !numbers then none else Fields.all.findSome? fun (f, V) =>
      if V.nouns.any (fun n => (n.sing.filterMap fun i => match i with | .w w => some w | _ => none) == ws &&
          (n.arg.map (·.2.1)) == some (.fn .real .prop)) then some f else none
    match field with
    | some f => s!"type mismatch: {d}; the field {f} of the vocabulary has \"{noun}\" of a set of numbers (\\usepackage[vocab={f}]\{leanify})"
    | none => errMessage e
  else if e.code == E.ambiguous then
    s!"{d}; say which is meant in the text (By a … we mean …)"
  else if e.isFinding || e.code == E.nounWords then d
  -- (a letter that the sentence takes from the text, or that a symbol of the sentence was defined with, `For $x<1$, let $y=1-x$.`)
  else if e.code == E.free && !d.isEmpty then
    s!"{d} is not introduced at this place, and the sentence or a symbol in it depends on it: say before what {d} is (Let ${d}$ be …)"
  else if e.code == E.dependence then
    s!"the dependence of a constant is stated by variables ($k$, $I$) or the fixed data, not by \"{d}\"; name the variables it stands for"
  else errMessage e

/-- Line and column (both from 1) of a code point offset. -/
def lineCol (lines : List (List Nat)) (off : Nat) : Nat × Nat := Id.run do
  let mut o := off
  let mut ln := 1
  for l in lines do
    if o ≤ l.length then return (ln, o + 1)
    o := o - (l.length + 1)
    ln := ln + 1
  return (ln, 1)

/-- The offset at which every line starts, and the offset after the last line. -/
def lineStarts (lines : List (List Nat)) : Array Nat := Id.run do
  let mut acc : Array Nat := #[]
  let mut o := 0
  for l in lines do
    acc := acc.push o
    o := o + l.length + 1
  return acc.push o

/-- `lineCol` from the starts of the lines: the reports ask for the line of every
sentence, and an article has thousands of them. -/
def lineColAt (starts : Array Nat) (off : Nat) : Nat × Nat := Id.run do
  let n := starts.size - 1
  if n == 0 || off ≥ starts[n]! then return (n + 1, 1)
  -- (invariant: `starts[lo] ≤ off < starts[hi]`)
  let mut lo := 0
  let mut hi := n
  for _ in [0:64] do
    if lo + 1 ≥ hi then break
    let mid := (lo + hi) / 2
    if starts[mid]! ≤ off then lo := mid else hi := mid
  return (lo + 1, off - starts[lo]! + 1)

def kindString : EnvKind → String
  | .text => "text"
  | .result n => Codes.toString n
  | .proof => "proof"

/-- Coverage of an article: per environment kind, the number of compiled,
failed and prose sentences. -/
structure Coverage where
  rows : List (String × Nat × Nat × Nat) := []
  /-- The proofs, and those of them that are read completely. -/
  proofs : Nat := 0
  complete : Nat := 0
  /-- The noun phrases that stopped a sentence or a result (each as often as it did):
  the candidates for the notions of the article that it does not define. -/
  nouns : List String := []

def Coverage.add (c : Coverage) (kind : String) (outcome : Outcome) : Coverage :=
  let (a, b, p) := match outcome with
    | .compiled _ _ => (1, 0, 0) | .failed _ => (0, 1, 0) | .prose => (0, 0, 1)
  match c.rows.find? (·.1 == kind) with
  | some _ => { c with rows := c.rows.map fun (k, x, y, z) => if k == kind then (k, x + a, y + b, z + p) else (k, x, y, z) }
  | none => { c with rows := c.rows ++ [(kind, a, b, p)] }

def Coverage.render (c : Coverage) : String :=
  let line (k : String) (a b p : Nat) := s!"  {k}: {a} compiled, {b} failed, {p} prose (of {a + b + p})"
  let total := c.rows.foldl (fun (x, y, z) (_, a, b, p) => (x + a, y + b, z + p)) (0, 0, 0)
  String.intercalate "\n" (c.rows.map (fun (k, a, b, p) => line k a b p) ++
    [line "all" total.1 total.2.1 total.2.2] ++
    (if c.proofs == 0 then [] else
      [s!"  complete proofs: {c.complete} of {c.proofs} (a result is derived from a proof that is read completely)"]))

def resultKind : EnvKind → String
  | .result _ => "results"
  | .proof => "proofs"
  | .text => "text"

/-- Environments that discuss rather than state: a sentence of a remark, an example
or a conjecture without a reading is not a gap in a statement. -/
def wDiscussion : List Codes := [w!"remark", w!"example", w!"conjecture"]

/-! ### Where an undefined symbol comes from

A symbol is often undefined because the sentence that defines it was not read:
`\beta` in `It holds that …`, when the sentence `… are $\beta(C)\coloneqq…$,
$\xi(C)\coloneqq…$` failed on `\xi`. The check then reports the defining sentence,
with the later sentences that fail for the symbol, instead of each of them. The
defining sentence is found in the source: the symbol, its subscripts and its
arguments, then `\coloneqq`. In a proof, a symbol of the statement it proves is
defined by the statement. -/

def skipGroup (op cl : Char) : Nat → Nat → List Char → Option (List Char)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | f + 1, d, c :: cs =>
    if c == cl then (if d == 0 then some cs else skipGroup op cl f (d - 1) cs)
    else if c == op then skipGroup op cl f (d + 1) cs
    else skipGroup op cl f d cs

/-- Skip what may follow a defined symbol before `\coloneqq`: spaces, sub- and
superscripts, sizing commands and an argument list. -/
def afterHead : Nat → List Char → List Char
  | 0, cs => cs
  | f + 1, cs =>
    match cs with
    | ' ' :: r | '\n' :: r => afterHead f r
    | '_' :: '{' :: r | '^' :: '{' :: r =>
      match skipGroup '{' '}' 10000 0 r with | some r' => afterHead f r' | none => cs
    | '_' :: '\\' :: r | '^' :: '\\' :: r => afterHead f (r.dropWhile Char.isAlpha)
    | '_' :: _ :: r | '^' :: _ :: r => afterHead f r
    | '(' :: r => match skipGroup '(' ')' 10000 0 r with | some r' => afterHead f r' | none => cs
    | '\\' :: r =>
      let n := String.ofList (r.takeWhile Char.isAlpha)
      if ["bigl", "Bigl", "left", "bigr", "Bigr", "right"].contains n then
        afterHead f (r.dropWhile Char.isAlpha) else cs
    | _ => cs

/-- The positions in `t` where the symbol `m` occurs as a whole symbol. -/
def occurrences (t m : List Char) : List (List Char) := Id.run do
  let mut out := []
  let mut prev : Option Char := none
  let mut r := t
  for _ in [0:t.length] do
    match r with
    | [] => break
    | c :: rest =>
      if r.take m.length == m then
        let after := r.drop m.length
        let okBefore := match m.head?, prev with
          | some h, some p => h == '\\' || !(p.isAlpha || p == '\\')
          | _, _ => true
        let okAfter := match m.getLast?, after.head? with
          | some l, some a => !(l.isAlpha && a.isAlpha)
          | _, _ => true
        if okBefore && okAfter then out := out ++ [after]
      prev := some c
      r := rest
  return out

/-- The spellings of a symbol in the source: `\bar{a}` is also written `\bar a`. -/
def spellings (m : String) : List (List Char) :=
  let cs := m.toList
  match cs with
  | '\\' :: r =>
    let n := r.takeWhile Char.isAlpha
    match r.dropWhile Char.isAlpha with
    | '{' :: x => if x.getLast? == some '}' then [cs, '\\' :: n ++ ' ' :: x.dropLast] else [cs]
    | _ => [cs]
  | _ => [cs]

/-- The spellings of the defining sign that the lexer reads. -/
def defSigns : List String := ["\\coloneqq", ":=", "\\vcentcolon=", "\\colonequals", "\\triangleq", "\\mathrel{:=}"]

/-- The text `t` defines the symbol `m` with `\coloneqq` (or `:=`). -/
def definesSym (t : List Char) (m : String) : Bool :=
  (spellings m).any fun sp => (occurrences t sp).any fun after =>
    let r := afterHead 32 after
    defSigns.any fun d => r.take d.length == d.toList

/-- The text `t` binds the symbol `m`: `$m\in A$`, `$m>0$`, `$m,y\in A$`, `$m$ be …`. -/
def bindsSym (t : List Char) (m : String) : Bool :=
  (spellings m).any fun sp => (occurrences t sp).any fun after =>
    let r := afterHead 32 after
    ["\\in", "\\ge", "\\le", ">", "<", ",", "$ be ", "$ denote"].any fun p => r.take p.length == p.toList

/-- The text `t` mentions the symbol `m`. -/
def mentions (t : List Char) (m : String) : Bool :=
  (spellings m).any fun sp => !(occurrences t sp).isEmpty

/-- The sentences as a report lists them. A definition of the running text that uses a letter in force is compiled in an environment of its own,
with copies of the sentences that introduce the letter (`Standing.ownDefinitions`); for the reader it is a sentence of the text. -/
def Doc.listed (d : Doc) : Array (Context × Nat × Nat) :=
  (d.sentences.map fun (c, a, b) => (if c.env < 2 * ownEnv then c else { c with kind := .text }, a, b)).toArray

/-- For each sentence, whether it is such a copy of a sentence that is listed already. A report lists it once. -/
def Doc.repeated (d : Doc) : Array Bool := Id.run do
  let copy (c : Context) : Bool := c.standing && 2 * ownEnv ≤ c.env
  let mut seen : Std.HashSet Nat := Std.HashSet.ofList ((d.sentences.filter fun (c, _, _) => !copy c).map fun (_, a, _) => a)
  let mut out : Array Bool := #[]
  for (c, a, _) in d.sentences do
    if copy c then
      out := out.push (seen.contains a)
      seen := seen.insert a
    else out := out.push false
  return out

/-- Whether text stands after `\begin{document}` on the same line, apart from commands with their arguments and a comment. The body of the
article is read from the next line on. -/
def textBesideBegin (l : List Nat) : Bool := Id.run do
  let mut depth := 0
  let mut name := false
  for c in (l.drop 16).map Char.ofNat do
    if depth > 0 then
      if c == '{' || c == '[' then depth := depth + 1
      else if c == '}' || c == ']' then depth := depth - 1
    else if c == '%' then return false
    else if c == '{' || c == '[' then
      depth := 1
      name := false
    else if c == '\\' then name := true
    else if !(name && c.isAlpha) then
      name := false
      if c.isAlpha || c == '$' then return true
  return false

/-- The text of a sentence without the examples that it quotes: `A careful author writes \emph{let $n$ be a positive integer}.` says nothing of `n`. An
example is a formula with words around it in `\emph{…}`, `\textit{…}`, `\enquote{…}` or between quotation marks. A sentence that stands there as a whole
quotes nothing. -/
def unquoted (t : List Char) : List Char := Id.run do
  let mut out : List Char := []
  let mut r := t
  for _ in [0:t.length] do
    match r with
    | [] => break
    | c :: rest =>
      let after : Option (List Char) := match ["\\emph{", "\\textit{", "\\enquote{"].find? fun p => r.take p.length == p.toList with
        | some p => skipGroup '{' '}' 10000 0 (r.drop p.length)
        | none =>
          if r.take 2 != ['`', '`'] then none else
          match (String.ofList (r.drop 2)).splitOn "''" with
          | quoted :: _ :: _ => some (r.drop (quoted.length + 4))
          | _ => none
      match after with
      | some r' =>
        let inside := String.ofList (r.take (r.length - r'.length))
        if inside.contains "let $" || inside.contains "Let $" then r := r' else
          out := c :: out
          r := rest
      | none =>
        out := c :: out
        r := rest
  return if out.any Char.isAlpha then out.reverse else t

/-- For every sentence that fails on an undefined symbol defined by an earlier
sentence that was not read: that sentence. -/
def rootsOf (d : Doc) (texts : Array (List Char)) : List (Nat × Nat) := Id.run do
  -- (as arrays: the reports index the sentences of an article, of which there are thousands)
  let S := d.sentences.toArray
  let O := d.outcomes.toArray
  let mut acc : List (Nat × Nat) := []
  for s in [0:d.sentences.length] do
    if let some (.failed e) := O[s]? then
      if e.code == E.undefined then
        let m := Codes.toString e.detail
        let (ctx, _, _) := S[s]!
        let unread (r : Nat) : Bool := match O[r]? with
          | some (.compiled _ _) => false | _ => true
        -- `Let $e\in[\eta_-(x),1]$.` binds `e` for the sentences after it
        let binding (t : List Char) : Bool :=
          let t := t.dropWhile Char.isWhitespace
          (t.take 4 == "Let ".toList || t.take 4 == "Fix ".toList ||
            (String.ofList t).contains "let $") && bindsSym t m
        let gives (t : List Char) : Bool := definesSym t m || binding t
        -- (what a result says of a letter holds in this result and in its proof; a definition with `\coloneqq` holds everywhere)
        let envOf (r : Nat) : Nat := (S[r]!).1.env
        let holds (r : Nat) : Bool :=
          let (rc, _, _) := S[r]!
          rc.env == ctx.env || definesSym texts[r]! m || match rc.kind with
            | .text => true
            | .result n => n == w!"definition" || (ctx.kind == .proof && !ctx.proves.isEmpty && rc.key == ctx.proves)
            | .proof => false
        let defining := (List.range s).filter fun r => unread r && holds r && gives texts[r]! && gives (unquoted texts[r]!)
        let statement := if ctx.kind == .proof && !ctx.proves.isEmpty then
            (List.range s).filter fun r =>
              let (rc, _, _) := S[r]!
              (match rc.kind with | .result _ => true | _ => false) && rc.key == ctx.proves &&
                unread r && mentions texts[r]! m
          else []
        -- (`Let $f$ be a real function. Let $f(\pi)=1$. Then $f(2)=1$.`: a sentence of the same result that is not read says something of a letter which the
        -- sentences before it introduce)
        let same (r : Nat) : Bool := match O[r]? with
          | some (.failed e') => e'.code == E.undefined && e'.detail == e.detail
          | _ => false
        let beside := (List.range s).filter fun r => unread r && envOf r == ctx.env && !same r && mentions texts[r]! m &&
          (List.range r).any fun t => !unread t && (envOf t == ctx.env || (S[t]!).1.kind == .text) && mentions texts[t]! m
        -- the latest definition, or the first sentence of the statement that names it
        match defining.max?, statement.min?, beside.max? with
        | some r, _, _ | none, some r, _ | none, none, some r => acc := acc ++ [(s, r)]
        | none, none, none => pure ()
  return acc

/-- For every undefined symbol, the sentences (in order) that fail because of it,
other than those traced to the sentence that defines it. -/
def undefinedUses (d : Doc) (rooted : List Nat) : List (String × List Nat) := Id.run do
  let O := d.outcomes.toArray
  let mut acc : List (String × List Nat) := []
  for s in [0:d.sentences.length] do
    if let some (.failed e) := O[s]? then
      if e.code == E.undefined && !rooted.contains s then
        let m := errMessage e
        acc := if acc.any (·.1 == m) then acc.map (fun (k, ss) => if k == m then (k, ss ++ [s]) else (k, ss))
          else acc ++ [(m, [s])]
  return acc

def andList : List String → String
  | [] => ""
  | [a] => a
  | [a, b] => s!"{a} and {b}"
  | a :: rest => s!"{a}, {andList rest}"

/-- The tokens of the sentences of an article, as the compiler segments them. -/
def sentenceToks (src : Source) : Array (List PTok) := Id.run do
  let some k := src.findIdx? isBeginDocument | return #[]
  let some ms := BodyMacros.macros src k | return #[]
  let bs := bodyBlocks (src.drop (k + 1)) (linesOffset (src.take (k + 1)))
  match lexSeg ms bs [] {} with
  | some (ss, _, st) => return ((Standing.expand (ss ++ segFinish st)).map (·.toks)).toArray
  | none => return #[]

/-- The notation of a sentence that neither the grammar nor the article defines:
commands of its formulas other than Greek letters, the commands the grammar reads,
and the symbols the article defines. -/
def unknownNotation (d : Doc) (toks : List PTok) : List String :=
  let keys := d.globs.map fun g => Codes.toString g.key
  -- (a relation with a note above it that is read, `\stackrel{d}{=}`, is not unknown)
  let toks := Notation.annotatedRel (toks.length + 1) toks
  let known (n : String) : Bool :=
    n == "leanifyeqd" || greekNames.contains n || structuralCmds.contains n || parserCmds.contains n ||
      Math.wFunctions.any (fun w => Codes.toString w == n) || keys.any fun k =>
      let c := "\\" ++ n
      k == c || (k.startsWith c && !((k.toList.drop c.length).head?.any Char.isAlpha))
  -- (a decoration after `_` or `^`, `W_\bullet`, `f^\ast`, is a part of a name)
  let decor (prev : Option PTok) (n : String) : Bool :=
    ["bullet", "ast", "star", "prime", "dagger", "circ", "natural", "sharp", "flat", "diamond"].contains n &&
      (prev.any fun q => q.tok == .msym 95 || q.tok == .msym 94)
  ((toks.zip ((none :: toks.map some).take toks.length)).filterMap fun (p, prev) => match p.tok with
    -- (a letter with a mark, `V'`, is a name)
    -- (a command that the body of the article defines, by its name there)
    | .cmd n =>
      let n' := if BodyMacros.sign.isPrefixOf n then n.drop BodyMacros.sign.length else n
      if p.math && !Math.isMarked n && !known (Codes.toString n) && !decor prev (Codes.toString n) then some ("\\" ++ Codes.toString n') else none
    | _ => none).eraseDups

/-- The noun phrases with which a sentence introduces objects: the words after `be a`,
`is an` and `exists a` (`Let $X$ be a Markov jump process with …` gives `Markov jump
process`), each with whether it follows `there is` or `there exists`. A formula joined to
the next word by a hyphen belongs to the phrase (`a finite $K_r$-free graph`); any other
formula after the first word ends it (`an integer $a>0$`). -/
def nounPhrases (t : List Char) : List (Bool × String) := Id.run do
  let stop := ["with", "and", "such", "that", "on", "of", "in", "for", "which", "where", "if", "or",
    "as", "to", "from", "is", "are", "whose", "at", "by", "satisfying", "depending", "independent"]
  -- the formula at the front of `cs`, and what follows it
  let mathAt (cs : List Char) : Option (List Char × List Char) :=
    match cs with
    | '$' :: r =>
      let m := r.takeWhile (· != '$')
      if (r.drop m.length).isEmpty then none else some ('$' :: m ++ ['$'], r.drop (m.length + 1))
    | '\\' :: '(' :: r => Id.run do
      let mut m : List Char := []
      let mut rest := r
      for _ in [0:r.length] do
        match rest with
        | '\\' :: ')' :: r' => return some ('$' :: m.reverse ++ ['$'], r')
        | c :: r' => m := c :: m; rest := r'
        | [] => return none
      return none
    | _ => none
  let mut out : List (Bool × String) := []
  let mut rest := t
  let mut before : List Char := []
  for _ in [0:t.length] do
    match rest with
    | [] => break
    | c :: r =>
      let s := String.ofList (rest.take 8)
      let pre := [" be a ", " be an ", " is a ", " is an ", " exists a ", " exists an "].find? fun (q : String) => s.startsWith q
      match pre with
      | some pre =>
        let there := (String.ofList (before.take 6).reverse).toLower == " there" ||
          (String.ofList (before.take 5).reverse).toLower == "there" || pre.startsWith " exists"
        -- the words of the phrase, and at most one formula
        let mut cs := rest.drop pre.length
        let mut words : List String := []
        let mut word : List Char := []
        let mut done := false
        for _ in [0:cs.length + 1] do
          if done then break
          match cs with
          | c :: r' =>
            if c.isAlpha || (c == '-' && !word.isEmpty) then
              word := word ++ [c]; cs := r'
            else
              let w := String.ofList word
              let ended := !word.isEmpty && (stop.contains w || words.length ≥ 5)
              if !word.isEmpty && !ended then words := words ++ [w]
              word := []
              if ended then done := true
              else if c == ' ' || c == '\n' then cs := r'
              else
                match mathAt cs with
                | some (m, r'') =>
                  -- (a formula belongs to the phrase if a hyphen joins it to a word, or
                  -- if it is at its front: `a $C^1$ map`)
                  if r''.head? == some '-' || words.isEmpty then
                    word := m; cs := r''
                  else done := true
                | none => done := true
          | [] =>
            if !word.isEmpty && !stop.contains (String.ofList word) then words := words ++ [String.ofList word]
            done := true
        -- (a formula alone is no noun phrase)
        if words.any fun w => (w.toList.reverse.takeWhile (· != '$')).any Char.isAlpha then
          out := out ++ [(there, String.intercalate " " words)]
        before := c :: before; rest := r
      | none => before := c :: before; rest := r
  return out.eraseDups

/-- Whether Leanify reads a sentence that introduces an object by the noun phrase `p`
(`Let $x$ be a P.`, or `There is a P $x$ such that $x=x$.` after `there is`), with the
vocabulary of the article. A phrase that is read there is not what stopped a sentence:
only a phrase that is not read as a noun phrase is named in a finding. -/
def readsNoun (V : Vocab) (own : List (List Codes)) (there : Bool) (p : String) : Bool :=
  let ws := (p.splitOn " ").filter (· != "")
  -- (a notion the article defines)
  let low := ws.map fun w => Codes.ofString w.toLower
  let sub (n : List Codes) : Bool := !n.isEmpty && (List.range (low.length + 1 - n.length)).any fun i =>
    (low.drop i).take n.length == n
  if own.any sub then true else
  let art := match p.toList.head? with
    | some c => if "aeiouAEIOU".contains c then "an" else "a"
    | none => "a"
  let line := if there then s!"There is {art} {p} $x$ such that $x=x$." else s!"Let $x$ be {art} {p}."
  let src : Source := ["\\documentclass{article}", "\\begin{document}", line, "\\end{document}"].map
    fun l => Codes.ofString l
  match (compileArticle V src).bind (·.outcomes.head?) with
  | some (.compiled _ _) => true
  -- (stopped by something else than the noun phrase)
  | some (.failed e) => e.code != E.noun && e.code != E.nounWords
  | _ => false

/-- The field of the vocabulary that has the noun phrase `p`, for a finding about a noun
that the vocabulary of the article does not have. -/
def fieldOfNoun (p : String) : Option String :=
  let ws := ((p.splitOn " ").filter (· != "")).map fun w => Codes.ofString w.toLower
  Fields.all.findSome? fun (f, V) =>
    let (h, noun, rest) := Compile.knownHead V [] ws
    if noun && rest.isEmpty && !h.isEmpty then some f else none

/-- The words that the reader names in its rules: every word in a `w!"…"` of the modules that read a
sentence. A word of a sentence that is not among
them, in no phrase of the vocabulary and no name of the article has no reading. -/
def grammarWords : Std.HashSet String :=
  let srcs : List String := [include_str "Grammar.lean", include_str "Doc.lean", include_str "Elab.lean",
    include_str "Lex.lean", include_str "Math.lean", include_str "Segment.lean", include_str "Wording.lean",
    include_str "Natural.lean", include_str "Compose.lean", include_str "Marks.lean"]
  srcs.foldl (fun acc src =>
    -- (`ph!"…"`: a phrase of `Natural`)
    (((src.replace "ph!\"" "w!\"").splitOn "w!\"").drop 1).foldl (fun acc part =>
      let w := (part.takeWhile (· != '"')).toString
      -- (also the words of a phrase written in one literal)
      (w.splitOn " ").foldl (fun acc x =>
        if !x.isEmpty && x.all Char.isAlpha then acc.insert x.toLower else acc) acc) acc) {}

/-- The forms of a word under which a rule or a phrase may have it: itself, and without a
plural or a verb ending (`trajectories`: `trajectory`; `approaches`: `approach`). -/
def wordForms (w : String) : List String :=
  let cut (suffix repl : String) : List String :=
    if w.endsWith suffix && w.length > suffix.length + 1 then [(w.dropEnd suffix.length).toString ++ repl] else []
  [w] ++ cut "ies" "y" ++ cut "es" "" ++ cut "s" "" ++ cut "ed" "" ++ cut "ed" "e" ++ cut "ing" "" ++ cut "ing" "e" ++
    cut "ly" "" ++ (if w.startsWith "non" && w.length > 5 then [(w.drop 3).toString] else [])

/-- The words of the phrases of a vocabulary. -/
def vocabWords (V : Vocab) : Std.HashSet String :=
  let ofPhrase (acc : Std.HashSet String) (p : Phrase) : Std.HashSet String :=
    p.foldl (fun acc i => match i with
      | .w c => ((Codes.toString c).toLower.splitOn "-").foldl (fun acc x => acc.insert x) (acc.insert (Codes.toString c).toLower)
      | _ => acc) acc
  let acc : Std.HashSet String := {}
  let acc := V.nouns.foldl (fun acc n => ofPhrase (ofPhrase acc n.sing) n.plural) acc
  let acc := V.mods.foldl (fun acc m => ofPhrase acc m.phrase) acc
  let acc := V.notions.foldl (fun acc n => ofPhrase acc n.name) acc
  let acc := V.adjectives.foldl (fun acc a => a.words.foldl (fun acc w => acc.insert (Codes.toString w).toLower) acc) acc
  let acc := V.generic.kinds.foldl (fun acc n => ofPhrase (ofPhrase acc n.sing) n.plural) acc
  let acc := V.generic.kindMods.foldl (fun acc m => ofPhrase acc m.phrase) acc
  let acc := V.generic.nouns.foldl (fun acc n => ofPhrase (ofPhrase acc n.sing) n.plural) acc
  let acc := V.generic.mods.foldl (fun acc m => ofPhrase acc m.phrase) acc
  V.generic.notions.foldl (fun acc n => ofPhrase acc n.name) acc

/-- `a, b and c`, with at most `k` items and `…` for the rest. -/
def fewOf (k : Nat) (xs : List String) : String :=
  let shown := xs.take k
  let s := String.intercalate ", " shown
  if xs.length > k then s ++ ", …" else s

/-- `line 3` or `lines 3, 7` (a line of another file with its file: `sec/a.tex:3`). -/
def linesText (ls : List String) : String :=
  let ls := ls.eraseDups
  s!"line{if ls.length == 1 then "" else "s"} {String.intercalate ", " ls}"

def capitalize (s : String) : String :=
  match s.toList with
  | c :: r => String.ofList (c.toUpper :: r)
  | [] => s

/-- The sentences before sentence `s` that belong to its context and are not read: those
of its result or proof and, for a sentence of a proof, those of the statement that the
proof proves. A claim of `s` is read with the variables and hypotheses of the sentences
before it that are read. If one of them is not read, the reading may lack a hypothesis
that the sentence makes, or keep one that it ends (a supposition after `This is a
contradiction.`, a case after `In the other case, …`): the claim as read is then not
the claim of the text, and the reports say so. A sentence of the running text is read
on its own. -/
def Doc.unreadBefore (d : Doc) (s : Nat) : List Nat :=
  match d.sentences[s]? with
  | none => []
  | some (ctx, _, _) =>
    if ctx.kind == .text then [] else
    -- the statement that a proof proves (as the compiler finds it: `envTable`)
    let proved : Option Nat := if ctx.kind != .proof then none else
      d.sentences.findSome? fun (c, _, _) => match c.kind with
        | .result _ => if c.key == ctx.proves then some c.env else none
        | _ => none
    (List.range s).filter fun t => match d.sentences[t]?, d.outcomes[t]? with
      | some (c, _, _), o =>
        (c.env == ctx.env || (c.kind != .text && some c.env == proved)) &&
          (match o with | some (.compiled _ _) => false | _ => true)
      | none, _ => false

/-- The claims that follow a sentence of their context that is not read
(`Doc.unreadBefore`), each with these sentences. -/
def Doc.openContext (d : Doc) : List (Nat × List Nat) :=
  (List.range d.claims.length).filterMap fun k =>
    match d.unreadBefore (d.claims[k]!).sent with
    | [] => none
    | ts => some (k, ts)

/-- What a result says of objects that none of its claims uses (`Claim.without`): the environment
of the result, its first claim without it, the sentence of the hypothesis (`none`: the one that
binds the letter) and the letters. The claims are read without it, so each of them says more than
the text does where no such object exists. Only of a result whose sentences are all read: a claim
that is not read may use the object. -/
def Doc.unusedHyps (d : Doc) : List (Nat × Nat × Option Nat × List Codes) :=
  let claims : List (Nat × Nat × Claim) := d.claims.zipIdx.filterMap fun (cl, k) => match cl.role with
    | .statement env => some (env, k, cl)
    | _ => none
  let unread : List Nat := (d.sentences.zip d.outcomes).filterMap fun ((c, _, _), o) => match o with
    | .compiled _ _ => none
    | _ => some c.env
  ((claims.map (·.1)).eraseDups.filter (!unread.contains ·)).flatMap fun env =>
    let own := claims.filter (·.1 == env)
    if own.any (·.2.2.without.isNone) then [] else
    ((own.flatMap fun e => e.2.2.without.getD []).eraseDups).filterMap fun x =>
      let has (e : Nat × Nat × Claim) : Bool := (e.2.2.without.getD []).contains x
      let before := own.takeWhile (!has ·)
      let after := own.drop before.length
      if !after.all has || before.any (fun e => x.2.any e.2.2.vars.contains) then none else
      after.head?.map fun e => (env, e.2.1, (if x.1 == 0 then none else some (x.1 - 1)), x.2)

/-- The letters `$x$`, `$y$` of the names `ns`, for a finding. -/
def lettersText (ns : List Codes) : String :=
  String.intercalate ", " (ns.map fun n => s!"${Codes.toString n}$")

/-- The words that the article and the vocabulary have: those of the phrases of the
vocabulary and of the names that the article defines. -/
def knownWords (V : Vocab) (d : Doc) : Std.HashSet String :=
  d.names.foldl (fun acc (n : List Codes × Nat) =>
    n.1.foldl (fun acc w => acc.insert (Codes.toString w).toLower) acc) (vocabWords V)

/-- The words of a sentence that have no reading: in no rule of the reader, in no phrase of
the vocabulary and in no name that the article defines (`known`). -/
def wordsWithoutReading (known : Std.HashSet String) (ts : List PTok) : List String :=
  (ts.filterMap fun (t : PTok) => match t.tok with
    | .word w =>
      let x := (Codes.toString w).toLower
      if x.length < 3 || !x.all Char.isAlpha then none else
      if (wordForms x).any (fun y => grammarWords.contains y || known.contains y) then none else some x
    | _ => none).eraseDups

/-- Where the reading of a sentence that is not read stops. -/
inductive Stop where
  /-- A form reads the sentence, and what it says is not read. -/
  | form
  /-- A form reads its beginning, up to the words `before`, and none reads it with the
  words `after` after them. -/
  | upTo (before after : List String)
  /-- No form reads its beginning, the words `first`. -/
  | start (first : List String)
  /-- A form reads its words with another formula in the place of `text`, which is not read. -/
  | formula (text : String)
  /-- A form reads it without a condition in parentheses. -/
  | aside
  /-- It ends without a period, and a form reads it with one. -/
  | period
  /-- It is a question, which claims nothing. -/
  | question
  /-- It has no words. -/
  | empty

/-- Does the sentence with the tokens `ts` end without a period? (A display ends with it inside.) -/
def noPeriod (ts : List PTok) : Bool :=
  let last := ts.reverse.find? fun p => match p.tok with | .mclose | .finish _ => false | _ => true
  last.any fun p => ![Tok.punct 46, .msym 46, .punct 63, .msym 63].contains p.tok

/-- Is the sentence with the tokens `ts` one without a period at its end that is read with
one, or a question? (A sign alone, `$\square$`, is no sentence.) -/
def endStop (ctx : Context) (ts : List PTok) : Option Stop :=
  let says := ts.any fun p => Flex.isRelTok p.tok || match p.tok with | .word _ => true | _ => false
  if (ts.getLast?.map (·.tok)) == some (.punct 63) then some .question
  else if says && noPeriod ts &&
      (Grammar.parseSentence { ctx, toks := ts ++ [⟨.punct 46, 0, false⟩], start := 0, stop := 0 }).isSome then
    some .period
  else none

/-- The words and the places of the formulas of a sentence, with the signs at them that can stop its reading: `Then:`, `($…$)`. -/
def shownWords (ps : List PTok) : List String :=
  let showTok (p : PTok) : Option String := match p.tok with
    | .word w => some (Codes.toString w)
    | .mopen => some "$…$"
    | .begin e => if Lex.wDisplayEnvs.contains e then some "\\[…\\]" else none
    | _ => none
  let rec go : List PTok → List String → String → List String
    | [], acc, _ => acc.reverse
    | p :: ps, acc, front =>
      if p.math && p.tok != .mopen then go ps acc front else
      match p.tok with
      | .punct 40 => go ps acc (front ++ "(")
      -- (`by the bound (\ref{…}) we have …`: a reference is left out, and nothing stands in its parentheses)
      | .punct 41 =>
        if front.endsWith "(" then go ps ((front ++ "…)") :: acc) "" else
        match acc with
        | a :: rest => go ps ((a ++ ")") :: rest) front
        | [] => go ps acc front
      | .punct c =>
        match acc with
        | a :: rest => go ps (if [58, 59].contains c then (a ++ String.singleton (Char.ofNat c)) :: rest else acc) front
        | [] => go ps acc front
      | _ => match showTok p with
        | some w => go ps ((front ++ w) :: acc) ""
        | none => go ps acc front
  go ps [] ""

/-- A sentence without the conditions that stand in parentheses, `Let $x$ be a real number ($x\ne1$).`, `Set $a_n=\frac1n$ (for $n\ge1$).` -/
def withoutAsides : Nat → List PTok → List PTok
  | 0, ts => ts
  | _ + 1, [] => []
  | f + 1, t :: ts =>
    if t.math || t.tok != .punct 40 then t :: withoutAsides f ts else
    let r := match ts with
      | w :: r => if Flex.isWs w [w!"for", w!"with", w!"if", w!"where"] then r else ts
      | [] => []
    if (r.head?.map (·.tok)) != some .mopen then t :: withoutAsides f ts else
    let inner := r.takeWhile (·.tok != .mclose)
    match r.drop (inner.length + 1) with
    | c :: rest => if !c.math && c.tok == .punct 41 && inner.any (Flex.isRelTok ·.tok) then withoutAsides f rest else t :: withoutAsides f ts
    | [] => t :: withoutAsides f ts

/-- Where the reading of the sentence with the tokens `ts` stops: its longest beginning that
is a sentence of a form that is read, cut before a word of the text. -/
def proseStop (ctx : Context) (ts : List PTok) : Stop :=
  let shown := shownWords
  -- (a cut before a word of the text or a parenthesis, not inside a formula)
  let cuts := (List.range ts.length).filter fun k => k > 0 && (match ts[k]? with
    | some p => !p.math && (match p.tok with | .word _ => (ts[k - 1]?).all (·.tok != .punct 40) | .punct 40 => true | _ => false)
    | none => false)
  -- (in the standard forms of its words, `whenever` for `as soon as`)
  let standard (ts : List PTok) : List PTok :=
    let n := 2 * ts.length + 20
    let ts := Notation.satisfiesForm n (Notation.seqRanges n (Notation.andOver n (Notation.familyVars (Notation.rewriteWords Notation.standardWords n none (Notation.plainWordings ts)))))
    Notation.unbraceFont n (Notation.oneToOne n (Notation.dropCounts (Notation.dropUnconstraining n (Notation.standardForms n false false none (Natural.closedGroups ts)))))
  let parsed (ts : List PTok) : Bool := (Grammar.parseSentence { ctx, toks := standard ts, start := 0, stop := 0 }).isSome
  -- (also by a small step, `Since $x>3$, we have $x>2$.`: not many words without a formula, nor the beginnings of a very long sentence, which would
  -- take seconds; at most `limit` sentences are tried, fewer for the many beginnings of a sentence than for the sentence)
  let read (limit : Nat) (ts : List PTok) : Bool := parsed ts || (ts.length ≤ (if ts.any (·.math) then 200 else 15) &&
    !(Natural.readings (fun _ ts => if parsed ts then [[()]] else []) false limit { avoid := [], inResult := ctx.kind matches .result _, inProof := ctx.kind == .proof } ts).isEmpty)
  let reads (k : Nat) : Bool :=
    let pre := ts.take k
    let pre := (pre.reverse.dropWhile fun p => p.tok == .punct 44).reverse
    read 16 (pre ++ [⟨.punct 46, 0, false⟩])
  -- (a sentence whose form is read, and not what it says: no place to name)
  if (Grammar.parseSentence { ctx, toks := ts, start := 0, stop := 0 }).isSome then .form else
  match endStop ctx ts with
  | some e => e
  | none =>
  if read 40 ts then .form else
  let bare := withoutAsides (ts.length + 1) ts
  if bare.length != ts.length && read 16 bare then .aside else
  -- (`Then there is $x$ with $f(x)=\max f$.`: a form reads the words, with another formula in this place)
  let unreadFormula (f : List PTok) : Bool :=
    let inner := (f.drop 1).dropLast
    !inner.isEmpty && (match Math.simplify (inner.length + 1) inner with
      | none => true
      | some ms =>
        let ms := (Grammar.hoist ms).1
        (Math.parseFormula ms).isNone && (Math.parseSig ms).isNone && (Grammar.binderMath ms).isNone && (Grammar.splitVars ms).isNone && (Grammar.seqBound ms).isNone) &&
      ![[w!"We", w!"have"], [w!"Let"]].any fun front => parsed (front.map (⟨.word ·, 0, false⟩) ++ f ++ [⟨.punct 46, 0, false⟩])
  let parts := (Flex.segs ts).map fun s => (s.2, s.1 && unreadFormula s.2)
  let simple (f : List PTok) : List PTok :=
    f.take 1 ++ [⟨.mvar 120, 0, true⟩] ++ (if f.any (Flex.isRelTok ·.tok) then [⟨.msym 61, 0, true⟩, ⟨.mnum 1, 0, true⟩] else []) ++
      ((f.dropLast.getLast?.toList.filter (·.tok == .msym 46)) ++ (f.getLast?).toList)
  let other := parts.find? (·.2)
  if other.isSome && read 16 (parts.flatMap fun s => if s.2 then simple s.1 else s.1) then .formula (Codes.toString (Marks.quoteOf ((other.map (·.1)).getD []))) else
  match cuts.reverse.find? reads with
  | some k => .upTo ((shown (ts.take k)).reverse.take 4 |>.reverse) ((shown (ts.drop k)).take 4)
  | none =>
    let first := (shown ts).take 5
    if first.isEmpty then .empty else .start first

/-- What stops a formula that no other hint names: a decimal number (`0.5`), an index with an
inequality (`\bigcup_{n\ge1}A_n`), or a set whose bars can be its separator or an absolute value
(`\{x\,|\,|x|<1\}`). -/
def formulaHint (ts : List PTok) : String :=
  let isNum (t : PTok) : Bool := match t.tok with | .mnum _ => true | _ => false
  let decimal := (ts.zip ((ts.drop 1).zip (ts.drop 2))).any fun (a, b, c) =>
    a.math && isNum a && b.tok == .msym 46 && isNum c && c.pos == b.pos + 1
  let bars := (List.range ts.length).any fun k => match ts.drop k with
    | ⟨.csym 123, _, true⟩ :: r =>
      let inner := r.takeWhile (·.tok != .csym 125)
      (inner.filter (·.tok == .msym 124)).length ≥ 3 && !(inner.any fun p => p.tok == .msym 58 || p.tok == .cmd w!"mid")
    | _ => false
  let index := (List.range ts.length).any fun k => match ts.drop k with
    | ⟨.cmd c, _, true⟩ :: r => (c == w!"bigcup" || c == w!"bigcap") &&
        (r.take 4).any fun p => [w!"ge", w!"geq", w!"le", w!"leq"].any fun s => p.tok == .cmd s
    | _ => false
  if decimal then "; a decimal number is not read (write \\frac12 for 0.5)"
  else if index then "; the index of a union or intersection is read with its bounds (write \\bigcup_{n=1}^\\infty A_n for \\bigcup_{n\\ge1} A_n)"
  else if bars then "; a set with several bars in its braces is not read (write : or \\mid for the bar that separates)"
  else ""

/-- An abbreviation that is not read, and the words to write for it (`s.t.`: `such that`). -/
def abbrevHint (ts : List PTok) : String :=
  let letter (t : PTok) : Option Nat := match t.tok with
    | .word [c] => some (if 65 ≤ c && c ≤ 90 then c + 32 else c)
    | _ => none
  let begins (ls : List Nat) (r : List PTok) : Bool :=
    (List.range ls.length).all fun i => (r[2 * i]?.bind letter) == ls[i]? &&
      (i + 1 == ls.length || (r[2 * i + 1]?).any (·.tok == .punct 46))
  let table : List (String × String) := [("w.l.o.g.", "without loss of generality"), ("w.r.t.", "with respect to"),
    ("i.i.d.", "independent and identically distributed"), ("s.t.", "such that")]
  match table.find? fun (a, _) =>
      let ls := (Codes.ofString a).filter (· != 46)
      (List.range ts.length).any fun k => begins ls (ts.drop k) with
  | some (a, ws) => s!"; {a} is not read (write \"{ws}\")"
  | none => ""

/-- `Let $xy\in H$.`, `for all $ab\in\mathbb{Z}$`: the letters stand for a product, and no binder introduces a product. -/
def boundProduct (ts : List PTok) : Option (List Codes) :=
  (List.range ts.length).findSome? fun k => do
    let t ← ts[k]?
    let w ← if t.math then none else match t.tok with | .word w => some (Grammar.lower w) | _ => none
    if ![w!"let", w!"all", w!"every", w!"each", w!"any", w!"fix"].contains w then none
    let body := (ts.drop (k + 2)).takeWhile (·.tok != .mclose)
    let head := body.takeWhile (·.tok != .cmd w!"in")
    if (ts[k + 1]?.map (·.tok)) != some .mopen || head.length == body.length then none
    let letters ← (head.filter fun t => match t.tok with | .csym _ => false | _ => true).mapM fun t => match t.tok with
      | .mvar c => some [c]
      | .cmd c => if Math.greekNames.contains c then some (92 :: c) else none
      | _ => none
    if letters.length < 2 then none
    some letters

/-- What to write instead. -/
def productReason (ts : List PTok) : Option String := (boundProduct ts).map fun ls =>
  let names := ls.map Codes.toString
  s!"${"".intercalate names}$ is a product, which introduces no letters: write ${",".intercalate names}\\in …$ for {if ls.length == 2 then "two" else "several"} elements, \
    or make it a condition on letters that are introduced before it (Suppose that ${"".intercalate names}\\in …$.)"

/-- What to write instead of a condition inside the name of a quantity, `The weight of a real number $x$ from $[0,1]$ is $w(x)=e$.` -/
def conditionReason (ts : List PTok) : Option String := do
  let (name, v, _) ← Natural.definitionIn (Natural.items (Flex.sentenceBody ts))
  let (_, own) ← Natural.definedSymbol v
  if !Natural.starts ph!"the" name || !Natural.nameSays [] own name then none
  let x := Codes.toString (own.headD [])
  some s!"the definition would lose what the name says of ${x}$: write it in front, and ${x}$ alone in the name (For a real number $x$ with $x>1$, the weight of $x$ is $w(x)=…$)"

/-- What to write instead of a definition under a condition in words, `If $x$ is positive, let $y=\sqrt x$.` -/
def underReason (ts : List PTok) : Option String := do
  let wordOf (p : PTok) : Codes := match p.tok with | .word w => if p.math then [] else Grammar.lower w | _ => []
  let begins : Bool := match (ts.take 3).map wordOf with
    | [a, b, c] => [w!"if", w!"when", w!"whenever", w!"assuming", w!"provided"].contains a || (a == w!"in" && (b == w!"case" || (b == w!"the" && c == w!"case")))
    | _ => false
  if !begins then none
  let r := (ts.dropWhile fun p => p.math || p.tok != .punct 44).drop 1
  let r := r.dropWhile fun p => [w!"then", w!"we"].contains (wordOf p)
  let verb :: next :: _ := r | none
  if ![w!"let", w!"set", w!"put", w!"define", w!"write", w!"denote"].contains (wordOf verb) || next.tok != .mopen then none
  -- (`…, let $y=\sqrt x$.`: a formula that gives a value, and nothing behind it)
  let formula := (r.drop 2).takeWhile (·.tok != .mclose)
  if !(formula.any fun p => p.tok == .msym 61 || p.tok == .cmd w!"coloneqq") then none
  if (r.drop (formula.length + 3)).any fun p => !(wordOf p).isEmpty then none
  some "a definition under a condition is not read: for one object that the text has introduced, state the condition first as an assumption (Suppose that $x$ is positive. Set $y=\\sqrt x$.); \
    for every such object, give a range (For every positive real number $x$, set $f(x)=\\sqrt x$.)"

/-- What to write instead of `Let $x$ and $y$ be such that $x+y=1$.`, which does not say what the letters are, and of `Prove that $x^2>0$.`, which claims nothing. -/
def openReason (ts : List PTok) : Option String := do
  let wordOf (p : PTok) : Codes := match p.tok with | .word w => if p.math then [] else Grammar.lower w | _ => []
  let first := wordOf (← ts.head?)
  if [w!"prove", w!"show"].contains first && (ts[1]?.map wordOf).any [w!"that", w!"the"].contains then
    some "it asks for a proof, and claims nothing: state the claim itself (Then $x^2>0$.)"
  else
  if first != w!"let" then none
  let objects := (ts.drop 1).takeWhile fun p => p.math || p.tok == .mopen || p.tok == .mclose || p.tok == .punct 44 || wordOf p == w!"and"
  let letters := objects.filterMap fun p => match p.tok with | .mvar c => some [c] | .cmd n => if Math.greekNames.contains n then some (92 :: n) else none | _ => none
  let alone := objects.all fun p => !p.math || match p.tok with
    | .mvar _ | .mnum _ | .mopen | .mclose | .lbrace | .rbrace | .msym 44 | .msym 95 => true
    | .cmd n => Math.greekNames.contains n
    | _ => false
  let next := ((ts.drop (1 + objects.length)).take 3).map wordOf
  if !alone || letters.isEmpty || objects.any (·.tok == .msym 95) ||
    !(next == ph!"be such that" || next.take 2 == ph!"such that" || [w!"with", w!"satisfy", w!"satisfying"].contains (next.headD [])) then none
  let names := (letters.eraseDups).map fun n => s!"${Codes.toString n}$"
  -- (`Let $f$ satisfy $f(1)=2$.`)
  let applied : Bool := (ts.zip (ts.drop 1)).any fun (p, q) => q.math && q.tok == .msym 40 && (match p.tok with | .mvar c => p.math && letters.contains [c] | .cmd n => p.math && letters.contains (92 :: n) | _ => false)
  let (all, are, one) := if names.length == 1 then (names.headD "", "is", if applied then "a function on $\\mathbb{R}$" else "a real number") else
    (s!"{", ".intercalate names.dropLast} and {names.getLast?.getD ""}", "are", if applied then "functions on $\\mathbb{R}$" else "real numbers")
  some s!"it does not say what {all} {are}: introduce {all} with a noun (Let {all} be {one} such that …), or, where the text has done so before, assume the condition (Suppose that …)"

/-- What to write instead of a condition in parentheses. -/
def asideText : String :=
  "it is read without the condition in parentheses, which no form reads: write the condition with a word (a real number $x$ with $x\\ne1$, $a_n=\\frac1n$ for $n\\ge1$)"

/-- Why a sentence is prose, in plain words: where its reading stops, and its words that
have no reading (`leanify check --prose --json`). -/
def proseReason (known : Std.HashSet String) (ctx : Context) (ts : List PTok) : String :=
  let q (ws : List String) : String := "\"" ++ " ".intercalate ws ++ "\""
  if let some r := productReason ts <|> conditionReason ts <|> underReason ts <|> openReason ts then r else
  let stop := match proseStop ctx ts with
    | .form => "its form is read, and what it says is not"
    | .upTo b a => s!"a form reads it up to {q b}, and none reads it with {q a} after that"
    | .start f => s!"no form reads its beginning {q (f ++ ["…"])}"
    | .formula f => s!"a form reads its words, and the formula {f} is not read"
    | .aside => asideText
    | .period => "it ends without a period, and a form reads it with one"
    | .question => "it is a question, which claims nothing"
    | .empty => "it has no words that a form reads"
  let stop := stop ++ formulaHint ts ++ abbrevHint ts
  let stop := match wordsWithoutReading known ts with
    | [] => stop
    | ws => s!"{stop}; no reading for {fewOf 4 (ws.map fun w => s!"\"{w}\"")}"
  if (endStop ctx ts).isNone && !(shownWords ts).isEmpty && noPeriod ts then stop ++ "; it ends without a period" else stop

/-! ## Words that no claim says

The claims of a sentence can leave out some of its words: a reason in words, the words before `that is`, the digits after `\approx` (`Doc.passed`), a condition
in a tag or in a marginal note. A heading can say for what its result or its item holds (`Context.headings`). The reading passes over such words, and every report
lists them. -/

/-- The source from `a` to `b` on one line, without comments. -/
def printedPart (all : Array Nat) (a b : Nat) : String :=
  let ls := (all.extract a b).toList.splitOn 10
  " ".intercalate ((ls.flatMap fun l => (Codes.toString (BodyMacros.printed l)).splitOn " ").filter (!·.isEmpty))

/-- Whether a tag or a note says when something holds. The number or the name of a formula does not. -/
def saysWhen (t : Codes) : Bool :=
  let letters := t.map fun c => if Lex.isLetter c then Lex.lower c else 32
  let words := letters.splitOn 32
  t.any [60, 61, 62].contains || words.any [w!"if", w!"when", w!"whenever", w!"unless", w!"provided", w!"assuming", w!"for", w!"only", w!"except",
    w!"le", w!"leq", w!"ge", w!"geq", w!"ne", w!"neq", w!"in"].contains

/-- The conditions in the tags and the marginal notes of a part of the source, `\tag{if $x\ge7$}` and `\marginpar{for $x>1$ only}`: layout for the lexer. -/
def notedConditions : Nat → Codes → List String
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, c :: cs =>
    if c != 92 then notedConditions f cs else
    let name := (Lex.takeWhile Lex.isLetter cs).1
    let r := match cs.drop name.length with | 42 :: r => r | r => r
    match (if [w!"tag", w!"marginpar", w!"marginnote"].contains name then r else []) with
    | 123 :: r => match Lex.group 100000 0 r [] with
      | some (t, r', _) => (if saysWhen t && (name == w!"tag" || t.contains 36) then [Codes.toString t] else []) ++ notedConditions f r'
      | none => notedConditions f r
    | _ => notedConditions f cs

/-- Words that no claim says. -/
structure PassedOver where
  sentence : Nat
  /-- The heading of the result, the proof or the item of the sentence. -/
  heading : Bool
  text : String

/-- The words of the article that no claim says, in their order. A heading stands at the first sentence behind it that is read. -/
def Doc.passedOver (d : Doc) (all : Array Nat) : List PassedOver := Id.run do
  let S := d.listed
  let repeated := d.repeated
  let O := d.outcomes.toArray
  let mut out : List PassedOver := []
  let mut headings : List Nat := []
  for s in [0:S.size] do
    let (ctx, a, b) := S[s]!
    let read := match O[s]? with | some (.compiled _ _) => true | _ => false
    if repeated[s]! || ctx.standing || !read then continue
    for (x, y) in ctx.headings do
      unless headings.contains x do
        headings := x :: headings
        out := ⟨s, true, printedPart all x y⟩ :: out
    for (x, y) in (d.passed.lookup s).getD [] do
      out := ⟨s, false, printedPart all x y⟩ :: out
    -- (also a note behind the sentence, before the next one and before the end of the result)
    let next := match S[s + 1]? with | some (_, a', _) => max b a' | none => all.size
    let behind := (((Codes.toString (all.extract b next).toList).splitOn "\\end{").headD "").splitOn "\\begin{" |>.headD ""
    let text := (Codes.toString (all.extract a b).toList ++ behind).splitOn "\n" |>.map fun l => BodyMacros.printed (Codes.ofString l)
    for t in text.flatMap fun l => notedConditions (l.length + 1) l do
      out := ⟨s, false, t⟩ :: out
  return out.reverse

/-- The number of sentences and headings that have such words. -/
def passedCount (over : List PassedOver) : Nat := (over.map fun p => (p.sentence, p.heading)).eraseDups.length

/-- `Theorem t1`, or the beginning of the statement of a result without a label: the name of the environment of sentence `s`. -/
def Doc.envName (d : Doc) (all : Array Nat) (s : Nat) : String :=
  let S := d.listed
  let (ctx, _, _) := S[s]!
  if !ctx.label.isEmpty then s!"{capitalize (kindString ctx.kind)} {Codes.toString ctx.label}" else
  let first := ((List.range S.size).find? fun t => (S[t]!).1.env == ctx.env && !(S[t]!).1.standing).getD s
  let (_, a, b) := S[first]!
  s!"{capitalize (kindString ctx.kind)} \"{printedPart all a (a + min 32 (b - a))}{if b - a > 32 then "…" else ""}\""

/-- Diagnostics for a compiled document. A result (theorem, lemma, …) whose
sentences have no reading is reported once, at its first such sentence, with the
notation in them that nothing defines. A sentence that failed is reported with
what stopped it. An undefined symbol is reported once: at the sentence that
defines it if that sentence was not read, otherwise at its first use, with the
later sentences that fail for the same symbol (they follow from the first). A
sentence with `\coloneqq` that has no reading is reported wherever it is.
Sentences of remarks, examples and conjectures without a reading are not
reported. `prose` also lists the sentences of proofs (and of remarks) without a
reading, and the proof sentences whose construction is not supported; `claims`
prints the reading of every claim, `definitions` that of every definition too, and `defined`
what each claim and definition needs in order to be meaningful (nonzero denominators,
arguments inside domains). -/
def diagnostics (V : Vocab) (rel : String) (lines : List (List Nat)) (d : Doc)
    (prose claims : Bool) (origin : Nat → String × Nat := fun l => (rel, l)) (defined : Bool := false)
    (definitions : Bool := false) : List String × Coverage := Id.run do
  let mut out : List String := []
  let mut cov : Coverage := {}
  let cs := V.printNames
  let gs := d.printNames
  let symbols := d.globNames
  let all := (joinLines lines).toArray
  let starts := lineStarts lines
  let S := d.listed
  let repeated := d.repeated
  let O := d.outcomes.toArray
  let over := d.passedOver all
  let texts : Array (List Char) := S.map fun (_, a, b) =>
    (Codes.toString (all.extract a b).toList).toList
  let toks := sentenceToks lines
  let roots := rootsOf d texts
  let undef := undefinedUses d (roots.map (·.1))
  -- the line of a sentence, as a finding names it (with its file, in an input file)
  let lineOf (s : Nat) : String :=
    let (file, l) := origin (lineColAt starts (S[s]!).2.1).1
    if file == rel then toString l else s!"{file}:{l}"
  let excerpt (s : Nat) : String :=
    let (_, a, b) := S[s]!
    let text := Codes.toString (all.extract a (a + min 90 (b - a))).toList
    let text := text.replace "\n" " "
    if b - a > 90 then text ++ "…" else text
  -- the words of unread sentences that have no reading: in no rule of the reader, in no
  -- phrase of the vocabulary and in no name that the article defines
  let known : Std.HashSet String := knownWords V d
  let unknownWords (ss : List Nat) : List String :=
    (ss.flatMap fun s => wordsWithoutReading known (toks[s]?.getD [])).eraseDups
  let unknownIn (ss : List Nat) : String :=
    match (ss.flatMap fun s => unknownNotation d (toks[s]?.getD [])).eraseDups with
    | [] => ""
    | ns =>
      -- (an inclusion sign that the article has not explained: the finding says how to)
      let (signs, others) := ns.partition fun n => n == "\\subset" || n == "\\supset"
      let sign := match signs with
        | [] => ""
        | n :: _ => s!"; {failedMessage ⟨E.undefined, n.toList.map Char.toNat⟩}"
      sign ++ (if others.isEmpty then "" else s!"; unknown notation {fewOf 4 others}")
  -- the symbols a sentence that was not read leaves undefined, and where
  let consequences (s : Nat) : String :=
    let deps := (roots.filter (·.2 == s)).map (·.1)
    if deps.isEmpty then "" else
      let syms := (deps.filterMap fun t => match (O[t]? : Option Outcome) with
        | some (Outcome.failed e) => some (Codes.toString e.detail) | _ => none).eraseDups
      s!"; {andList syms} {if syms.length == 1 then "is" else "are"} then undefined at {linesText (deps.map lineOf)}"
  -- a letter that the running text binds to the end of a section before this one
  let ended (s : Nat) (e : Err) : String :=
    if (e.code != E.undefined && e.code != E.free) || e.detail.isEmpty then "" else
    let (ctx, _, _) := S[s]!
    let binds (t : Nat) : Bool :=
      let (c, _, _) := S[t]!
      c.kind == .text && 0 < c.sec && c.sec < ctx.sec && (match Standing.standing (toks[t]?.getD []) with
        | some (false, r) =>
          -- (`$G=(V,E)$` binds its three letters)
          let first := (r.dropWhile (!·.math)).takeWhile (·.math)
          let parts := if first.any (·.tok == .msym 61) && first.any (·.tok == .msym 40) then first.filterMap fun p => match p.tok with
            | .mvar c => some [c] | .cmd n => some (92 :: n) | _ => none else []
          (Standing.info r).1.contains e.detail || parts.contains e.detail
        | _ => false)
    match (List.range s).reverse.find? binds with
    | some t => s!" here (line {lineOf t} says what it is, and holds to the end of its section: begin that sentence with `Throughout,`)"
    | none =>
      -- (`Let $a>-1$.` after a sentence that is not read and may say what `a` is)
      if e.code != E.undefined || !Natural.byFormulaAlone e.detail (Natural.items (toks[s]?.getD [])) then "" else
      let mayBind (t : Nat) : Bool :=
        let (c, _, _) := S[t]!
        let ofText := c.kind == .text
        (match O[t]? with | some (.compiled _ _) => false | _ => true) && (ofText || c.env == ctx.env) &&
          (introducedSymbols (toks[t]?.getD []) (ofText := ofText)).contains e.detail
      match (List.range s).reverse.find? mayBind with
      | some t =>
        let v := Codes.toString e.detail
        let kind := if Math.isIndexLetter e.detail then "an integer" else "a real number"
        s!" here (line {lineOf t}, which is not read, may say what it is, and a formula alone does not: say it here, `Let ${v}$ be {kind} with …`)"
      | none => ""
  -- a sentence of a statement without a reading leaves the statement partly
  -- unchecked: always reported, once per statement
  let stated (ctx : Context) : Bool := match ctx.kind with
    | .result n => !wDiscussion.contains n | _ => false
  let isProse (s : Nat) : Bool := O[s]?.getD .prose == .prose
  -- Keep these sentences unread for certification. Only the diagnostic changes.
  let promptKind (s : Nat) : Option String := do
    guard (isProse s)
    let ⟨.word w, _, _⟩ :: rest := toks[s]?.getD [] | none
    let first := Grammar.lower w
    if first == w!"determine" then
      let ⟨.word next, _, _⟩ :: _ := rest | none
      guard (Grammar.lower next == w!"whether")
      return "instruction"
    guard ([w!"is", w!"are", w!"does", w!"do", w!"can", w!"must"].contains first)
    guard ((String.ofList texts[s]!).trimAscii.endsWith "?")
    return "question"
  -- a sentence of the notions block that defines nothing is commentary, as a sentence of
  -- the running text is, unless it begins as a context does (`Let …`, `Suppose …`): one
  -- that is not read would be missing from the definitions after it
  let contextStart (t : Nat) : Bool :=
    match (toks[t]?.getD []).findSome? fun (p : PTok) => match p.tok with
      | .word w => some (Grammar.lower w) | _ => none with
    | some w => [w!"let", w!"suppose", w!"assume", w!"fix", w!"if", w!"for", w!"given", w!"when", w!"where",
        w!"then", w!"throughout"].contains w
    | none => false
  let commentary (t : Nat) : Bool := (S[t]!).1.notions && isProse t && !contextStart t
  -- a proof with sentences that are not read, and not reported either (prose, or a
  -- construction of proofs the grammar does not have): its result can be checked, but
  -- it is not derived from the printed proof
  let quiet (t : Nat) : Bool := match O[t]? with
    | some (.compiled _ _) => false
    | some (.failed e) => e.code == E.unsupported
    | _ => true
  let derived (p : ProofInfo) : Bool := p.complete && !p.steps.isEmpty
  let unused := d.unusedHyps
  let namesLetter (t : Nat) (ns : List Codes) : Bool := (toks[t]?.getD []).any fun (p : PTok) => p.math && match p.tok with
    | .mvar ch => ns.any fun n => n.head? == some ch
    | .cmd nm => ns.any fun n => n.take (nm.length + 1) == 92 :: nm
    | _ => false
  -- a footnote to a sentence: up to the next sentence (`$x>0$.\footnote{…}`), without comments
  let hasFootnote (s : Nat) : Bool :=
    let (_, a, b) := S[s]!
    let next := match S[s + 1]? with | some (_, a', _) => max b a' | none => b
    ((Codes.toString (all.extract a next).toList).splitOn "\n").any fun l =>
      (((l.replace "\\%" "").splitOn "%").headD "" |>.splitOn "\\footnote").drop 1 |>.any fun r =>
        r.startsWith "{" || r.startsWith "["
  cov := { cov with proofs := d.proofs.length, complete := (d.proofs.filter derived).length }
  if let some k := lines.findIdx? isBeginDocument then
    if textBesideBegin (lines.getD k []) then
      let (file, l) := origin (k + 1)
      out := out ++ [s!"{file}:{l}:17: warning: the text after \\begin\{document} on this line is not read: begin it on the next line"]
  -- (only the first `leanifynotions` block is read before the text)
  for (_, k) in (lines.zipIdx.filter fun e => isNotionsBegin e.1).drop 1 do
    let (file, l) := origin (k + 1)
    out := out ++ [s!"{file}:{l}:1: warning: an article has one leanifynotions block: this one is read where it stands, so the text before it does not know its notions. Put its lines into the first block"]
  for s in [0:d.sentences.length] do
    if repeated[s]! then continue
    let (pctx, pa, _) := S[s]!
    if pctx.kind == .proof && (List.range s).all (fun t => (S[t]!).1.env != pctx.env) then
      if let some p := d.proofs.find? (·.env == pctx.env) then
        let sents := (List.range d.sentences.length).filter fun t => (S[t]!).1.env == p.env
        let unread := sents.filter quiet
        -- (only for a result whose statement is read: the others are reported themselves)
        let stated := !p.proves.isEmpty && (List.range d.sentences.length).any fun t =>
          let (rc, _, _) := S[t]!
          (match rc.kind with | .result _ => true | _ => false) && rc.key == p.proves &&
            (match O[t]? with | some (.compiled _ _) => true | _ => false)
        if !derived p && !unread.isEmpty && stated then
          let (pl, pc) := lineColAt starts pa
          let (pfile, pl) := origin pl
          let name := if (provesLabel p.proves).isEmpty then "the result before it" else Codes.toString p.proves
          out := out ++ [s!"{pfile}:{pl}:{pc}: info: the proof of {name} is not read completely \
            (Leanify cannot read {unread.length} of its {sents.length} sentences): {name} can be checked, \
            but it is not derived from this proof"]
    let (ctx, a, _) := S[s]!
    let (l, c) := lineColAt starts a
    let (rel, l) := origin l
    let o := O[s]?.getD .prose
    -- (a hypothesis about objects that no claim of the result uses: it is in no claim)
    -- (not one of the running text, which is about all of its results)
    for (_, _, h, ns) in unused.filter (fun (e, _, h, ns) => e == ctx.env && !ctx.standing &&
        (match h with
          | some t => t == s
          | none => (List.range (s + 1)).find? (fun t => (S[t]!).1.env == e && namesLetter t ns) == some s)) do
      let hyp := if h.isSome then "this hypothesis is in no claim" else s!"the condition on {lettersText ns} is in no claim"
      out := out ++ [s!"{rel}:{l}:{c}: warning: no claim of the result uses {lettersText ns}: {hyp}, and the claims \
        are made without it. If one needs it, say it there (If …, then …); if none does, leave it out"]
    -- (a footnote may add a condition, and it is not part of the reading)
    if stated ctx && !ctx.standing && (match o with | .compiled _ _ => true | _ => false) && hasFootnote s then
      out := out ++ [s!"{rel}:{l}:{c}: warning: the footnote to this sentence is not read, and the claims are made \
        without it. If it states a condition, say it in the text"]
    -- (a sentence of the standing context that is read is counted once, in the text)
    if !(ctx.standing && (match o with | .compiled _ _ => true | _ => false)) then
      cov := cov.add (resultKind ctx.kind) o
    -- (and what stops one is said once, not in every result that has it)
    if ctx.standing && (match o with | .failed _ => true | _ => false) &&
        (List.range s).any (fun t => (S[t]!).1.standing && (S[t]!).2.1 == a && O[t]? == some o) then continue
    match o with
    | .failed e =>
      if e.code == E.noun && !e.detail.isEmpty then cov := { cov with nouns := Codes.toString e.detail :: cov.nouns }
      if roots.any (·.1 == s) then pure () else
      let m := failedMessage e ++ ended s e
      let more := consequences s
      -- in a proof, a construction the grammar does not support is like prose
      if ctx.kind == .proof && e.code == E.unsupported && more.isEmpty then
        if prose then
          out := out ++ [s!"{rel}:{l}:{c}: info: proof sentence not read ({m}): {excerpt s}"]
      else
      let uses := if e.code == E.undefined then ((undef.find? (·.1 == errMessage e)).map (·.2)).getD [] else []
      match uses with
      | first :: later =>
        if first == s then
          let same := if later.isEmpty then "" else s!"; the same at {linesText (later.map lineOf)}"
          out := out ++ [s!"{rel}:{l}:{c}: warning: {m}: sentence not checked{same}{more}"]
      | [] => out := out ++ [s!"{rel}:{l}:{c}: warning: {m}: sentence not checked{more}"]
    | .prose =>
      -- a definition of the running text defines symbols of the article
      let defining := ctx.kind == .text && defSigns.any fun d => (String.ofList texts[s]!).contains d
      let more := consequences s
      if stated ctx && !commentary s then
        let env := (List.range d.sentences.length).filter fun t => (S[t]!).1.env == ctx.env && !(S[t]!).1.standing &&
          !commentary t
        let unread := env.filter fun t => isProse t && (promptKind t).isNone
        if let some k := promptKind s then
          out := out ++ [s!"{rel}:{l}:{c}: warning: {k} left unchecked. State the conclusion as a claim to check it{more}"]
        else if unread.head? == some s then
          let first := env.headD s
          -- a result without a label is named by the beginning of its statement
          let name := capitalize (kindString ctx.kind) ++
            (if !ctx.label.isEmpty then s!" {Codes.toString ctx.label}" else
              let (_, a0, b0) := S[first]!
              let t := (Codes.toString (all.extract a0 (a0 + min 32 (b0 - a0))).toList).replace "\n" " "
              s!" \"{t}{if b0 - a0 > 32 then "…" else ""}\"")
          let read := env.filter fun t => match O[t]? with
            | some (.compiled _ _) => true | _ => false
          let what := if !read.isEmpty then
              s!"is only partly checked: Leanify cannot read {unread.length} of its {env.length} sentences ({linesText (unread.map lineOf)})"
            else if env.any (fun t => (promptKind t).isSome) then
              s!"is not checked: Leanify cannot read {unread.length} of its {env.length} sentences ({linesText (unread.map lineOf)})"
            else if env.length == 1 then "is not checked: Leanify cannot read its statement"
            else s!"is not checked: Leanify cannot read any of its {env.length} sentences"
          -- the noun phrases of the unread sentences that are not read as nouns: one that
          -- is read where it stands (`an integer`, `there is a constant`) is not named
          let own := d.names.map (·.1)
          let phrases := ((unread.flatMap fun t => nounPhrases texts[t]!).eraseDups.filter
            fun (there, p) => !readsNoun V own there p).map (·.2) |>.eraseDups
          cov := { cov with nouns := phrases.reverse ++ cov.nouns }
          let phraseHint := match phrases with
            | [] => ""
            | ps =>
              -- (a field of the vocabulary that has one of the nouns is named)
              let field := match ps.findSome? fun p => (fieldOfNoun p).map fun f => (p, f) with
                | some (p, f) => s!" (the field {f} of the vocabulary has \"{p}\": \\usepackage[vocab={f}]\{leanify})"
                | none => ""
              s!"; not read as a noun: {fewOf 2 (ps.map fun p => s!"\"{p}\"")}{field}"
          let hint := unknownIn unread ++ phraseHint ++
            ((unread.map fun t => formulaHint (toks[t]?.getD [])).find? (!·.isEmpty)).getD ""
          -- (the words that have no reading: what stopped the statement, where no notation
          -- and no noun did)
          let wordHint := match unknownWords unread with
            | [] => ""
            | ws => s!"; no reading for {fewOf 4 (ws.map fun w => s!"\"{w}\"")}"
          -- (every word is known: the place where the reading stops, of the first unread
          -- sentence. Its longest beginning that is a sentence of a form that is read)
          let stopHint : String := match unread.head? with
            | none => ""
            | some t =>
              if let some r := productReason (toks[t]?.getD []) <|> conditionReason (toks[t]?.getD []) <|> underReason (toks[t]?.getD []) <|> openReason (toks[t]?.getD []) then s!"; {r}" else
              match proseStop (S[t]!).1 (toks[t]?.getD []) with
              | .form | .empty => "; docs/writing.md lists the forms it reads"
              | .upTo before after =>
                s!"; a form reads it up to \"{" ".intercalate before}\", and none reads it with \"{" ".intercalate after}\" after that (docs/writing.md lists the forms that are read)"
              | .start first =>
                s!"; no form reads its beginning \"{" ".intercalate first} …\" (docs/writing.md lists the forms that are read)"
              | .formula f => s!"; a form reads the words of the sentence, and the formula {f} is not read (docs/writing.md lists the notations that are read)"
              | .aside => "; " ++ asideText
              | .period => "; it ends without a period, and a form reads it with one: write the period"
              | .question => "; it is a question, which claims nothing: state the answer as a claim"
          -- (what the end of the sentence says comes first)
          let firstToks := (unread.head?.bind (toks[·]?)).getD []
          let atEnd : Bool := match unread.head? with
            | some t => (endStop (S[t]!).1 firstToks).isSome
            | none => false
          let hint := if atEnd then stopHint
            else (if hint.isEmpty then
              (if wordHint.isEmpty then stopHint
               else wordHint ++ " (docs/writing.md lists the forms that are read)") else hint) ++
              (if noPeriod firstToks && !(shownWords firstToks).isEmpty then "; it ends without a period" else "")
          let mores := String.join (unread.map consequences)
          out := out ++ [s!"{rel}:{l}:{c}: warning: {name} {what}{hint}{mores}"]
      else if !more.isEmpty then
        out := out ++ [s!"{rel}:{l}:{c}: warning: definition not read{unknownIn [s]}{more}"]
      else if prose && defining then
        out := out ++ [s!"{rel}:{l}:{c}: info: definition not read{unknownIn [s]}: {excerpt s}"]
      else if prose && ctx.notions then
        out := out ++ [s!"{rel}:{l}:{c}: info: commentary in the notions block (it defines nothing): {excerpt s}"]
      else if prose && ctx.kind != .text then
        out := out ++ [s!"{rel}:{l}:{c}: info: {kindString ctx.kind} sentence not read: {excerpt s}"]
    | .compiled ds ks =>
      if claims then
        for i in ds do
          -- a symbol for a quantity that the article does not define is a name, not a
          -- definition
          let named : Bool := match d.values[i]? with
            | some (.const j) => decide (V.consts.length ≤ j)
            | _ => false
          let verb := if named then "names, without a definition," else "defines"
          out := out ++ [s!"{rel}:{l}:{c}: info: {verb} {symbols.getD i s!"g{i}"} ({defName d i})"]
          -- (`--definitions`: what the definition says)
          if definitions && !named then
            match d.values[i]? with
            | some v => out := out ++ [s!"{rel}:{l}:{c}: info: definition of {gs.symbolOf symbols i}: {V.definitionTex cs gs i v}"]
            | none => pure ()
          -- (`--defined`: what the definition needs in order to be well defined)
          if defined then
            match d.values[i]? with
            | some v => if v.defined != .tt then
                out := out ++ [s!"{rel}:{l}:{c}: info: {gs.symbolOf symbols i} is well defined if: {V.namedTypes (v.defined.tex cs gs [])}"]
            | none => pure ()
        for k in ks do
          match d.claims[k]? with
          | some cl =>
            out := out ++ [s!"{rel}:{l}:{c}: info: claim {k}: {V.namedTypes (cl.body.tex cs gs [])}"]
            let sources := d.sourceKeys s
            unless sources.isEmpty do
              out := out ++ [s!"{rel}:{l}:{c}: info: attribution for claim {k} (no premises): {String.intercalate ", " sources}"]
            -- a claim after a sentence of its result or proof that is not read
            match d.unreadBefore s with
            | [] => pure ()
            | ts =>
              let ls := (ts.map lineOf).eraseDups
              out := out ++ [s!"{rel}:{l}:{c}: info: claim {k} follows {if ts.length == 1 then "a sentence" else s!"{ts.length} sentences"} \
                that Leanify does not read ({if ls.length == 1 then "line" else "lines"} {fewOf 6 ls}): its reading has the \
                hypotheses of the sentences that are read, and may lack one or keep one that has ended"]
            if defined && cl.body.defined != .tt then
              out := out ++ [s!"{rel}:{l}:{c}: info: claim {k} is meaningful if: {V.namedTypes (cl.body.defined.tex cs gs [])}"]
          | none => pure ()
      -- (the words that the reading of the sentence passes over)
      match over.filter (·.sentence == s) with
      | [] => pure ()
      | ps =>
        let shown := ps.map fun p => s!"{if p.heading then "the heading " else ""}\"{p.text}\""
        out := out ++ [s!"{rel}:{l}:{c}: info: passed over, no claim says {if ps.length == 1 then "it" else "them"}: {"; ".intercalate shown}"]
  return (out, cov)

/-- The end of a sentence in the text: its span ends one code point into its last
token, which may be the closing of a display (`\end{equation}`, `\]`, `$$`). -/
def sentenceEnd (all : Array Nat) (stop : Nat) : Nat :=
  if stop == 0 then 0 else
  -- (a closing command and its argument are short)
  match (all.extract (stop - 1) (stop + 200)).toList with
  | 92 :: r =>
    let name := r.takeWhile Lex.isLetter
    if name.isEmpty then stop + 1
    else match r.drop name.length with
      | 123 :: r' => stop + name.length + 1 + (r'.takeWhile (· != 125)).length + 1
      | _ => stop + name.length
  | 36 :: 36 :: _ => stop + 1
  | _ => stop

open Lean (Json toJson) in
/-- A finding `file:line:column: severity: message`, in its parts. -/
def findingJson (f : String) : Json :=
  let sevs := ["warning", "info", "error"]
  let cut := sevs.findSome? fun sev =>
    match f.splitOn s!": {sev}: " with
    | pre :: m :: more => some (pre, sev, String.intercalate s!": {sev}: " (m :: more))
    | _ => none
  match cut with
  | some (pre, sev, msg) =>
    let parts := pre.splitOn ":"
    let n := parts.length
    let file := String.intercalate ":" (parts.take (n - 2))
    Json.mkObj [("file", toJson file), ("line", toJson ((parts.getD (n - 2) "").toNat?.getD 0)),
      ("column", toJson ((parts.getD (n - 1) "").toNat?.getD 0)), ("severity", toJson sev),
      ("message", toJson msg)]
  | none => Json.mkObj [("message", toJson f)]

/-- The definitions of an article that are quantities it does not define (`Let $\chi(G)$
denote the chromatic number of a graph $G$.`): their value is a constant after those of the
vocabulary `V` that the article was compiled with. -/
def undefinedDefs (V : Vocab) (d : Doc) : List Nat :=
  (List.range d.values.length).filter fun i => match d.values[i]? with
    | some (.const j) => V.consts.length ≤ j
    | _ => false

/-- The constants of the vocabulary in a term. -/
def constsIn : Tm → List Nat
  | .const i => [i]
  | .app g x => constsIn g ++ constsIn x
  | .lam _ a b => constsIn a ++ constsIn b
  | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
  | .and x y | .or x y | .imp x y | .iff x y | .guard x y => constsIn x ++ constsIn y
  | .neg x | .abs x | .powNat x _ | .not x => constsIn x
  | .cases p v r => constsIn p ++ constsIn v ++ constsIn r
  | .all _ b | .ex _ b | .the _ b => constsIn b
  | _ => []

/-- What an article uses without defining it: the nouns and adjectives its preamble
declares, and the symbols it introduces for quantities that it does not define, each
with its name. A property that no definition and no claim uses is none of them. -/
def notDefinedHere (V : Vocab) (d : Doc) (tex : Bool := false) : List String :=
  let used := ((d.values ++ d.claims.map (·.body)).flatMap constsIn).eraseDups
  let idle := V.declaredProperties.filter fun p => !p.2.any used.contains
  ((V.declaredPhrases.filter fun p => !idle.any (·.1 == p)).map fun p => (Codes.toString p).replace " - " "-") ++ (undefinedDefs V d).map fun i =>
    let sym := d.globNames.getD i s!"g{i}"
    let sym := if tex then s!"${sym}$" else sym
    match d.names.find? (·.2 == i) with
    | some (ws, _) => s!"{sym} ({String.intercalate " " (ws.map Codes.toString)})"
    | none => sym

/-- The types in a term: those of its variables, those at which its constants stand, and the classes of the structures that it asks for. -/
def typeUses : Tm → List Ty
  | .constAt _ tys => tys
  | .inst t | .numAt _ t => [t]
  | .lam t a b => t :: typeUses a ++ typeUses b
  | .all t b | .ex t b | .the t b => t :: typeUses b
  | .app x y | .add x y | .sub x y | .mul x y | .div x y | .eq x y | .lt x y | .le x y
  | .and x y | .or x y | .imp x y | .iff x y | .guard x y => typeUses x ++ typeUses y
  | .neg x | .abs x | .powNat x _ | .not x => typeUses x
  | .cases p v r => typeUses p ++ typeUses v ++ typeUses r
  | _ => []

/-- The entries of the vocabulary that the definitions and the claims of an article use, each with its name in the readings (`#` stands for an argument)
and its Lean name. What the article does not define is no entry (`notDefinedHere`). -/
def usedEntries (V : Vocab) (d : Doc) : List (String × String) :=
  let ts := d.values ++ d.claims.map (·.body)
  let rec parts : Ty → List Ty
    | .fn a b | .tapp a b => parts a ++ parts b
    | t => [t]
  let types := ((ts.flatMap typeUses).eraseDups.flatMap parts).eraseDups.filterMap fun t => match t with
    | .base k => (V.typeLean[k]?).map fun l => (V.types.getD k [], l.1)
    | .tcon c => (V.tycons[c]?).map fun c => (c.name, c.lean)
    | _ => none
  let consts := ((ts.flatMap (·.constUses)).map (·.1)).eraseDups.filterMap fun i => (V.constLean[i]?).map fun l => (V.constNames.getD i [], l)
  ((types ++ consts).filter fun e => !e.2.isEmpty && !Vocab.isDeclaredName e.2).map fun e => (Codes.toString e.1, Codes.toString e.2)

/-- The results that the article quotes from the literature and does not prove (their
heading cites a source, and no proof of the article proves them), by label or by line:
the article assumes them. -/
def quotedResults (d : Doc) : List String :=
  let envs := (d.sentences.filterMap fun (ctx, _, _) =>
    match ctx.kind with
    | .result n =>
      if ctx.quoted && !(d.proofs.any fun p => p.proves == ctx.key) then
        some (ctx.env, s!"{Codes.toString n} {if ctx.label.isEmpty then s!"{ctx.env}" else Codes.toString ctx.label}")
      else none
    | _ => none).eraseDups
  envs.map (·.2)

/-- The nouns that stopped the reading and that the article could declare: words of
letters that no field of the vocabulary has, the most frequent first (at most `k`). A
phrase that ends with an adjective (`there is a unique $x$`, `let $S$ be a finite
$G$-set`: the noun is the formula) is not one, nor is one with a preposition. This is a
proposal to the author, who decides. -/
def nounCandidates (V : Vocab) (cov : Coverage) (k : Nat := 12) : List String :=
  let stop := ["of", "and", "or", "the", "a", "an", "with", "for", "in", "on", "to", "from", "by", "as", "at",
    "is", "are", "its", "this", "that", "such", "each", "every", "all", "whose", "which",
    "their", "over", "under", "between", "within", "after", "before", "toward", "towards", "above",
    "below", "whenever", "here", "there", "about", "into", "onto", "than", "not", "also"]
  let adjectives := ["finite", "infinite", "unique", "absolute", "fixed", "given", "certain", "single",
    "same", "other", "new", "arbitrary", "suitable", "deterministic", "satisfying", "containing",
    "evaluated", "displayed", "selected", "defined", "bounded", "unbounded", "nonempty", "empty",
    "strong", "weak", "definable", "measurable", "computable", "periodic", "countable", "nonnegative",
    "nonzero", "trivial", "nontrivial", "large", "small", "general", "special", "active",
    "attaining", "having", "lying", "acting", "dividing", "analogous", "possible", "generic", "good"]
  let isAdjective (w : String) : Bool := adjectives.contains w ||
    Fields.all.any fun (_, W) => W.mods.any fun m => m.phrase == [PItem.w (Codes.ofString w)]
  let ok (p : String) : Bool := !p.isEmpty && p.all (fun c => c.isAlpha || c == ' ') &&
    (p.splitOn " ").length ≤ 4 && !((p.splitOn " ").any stop.contains) &&
    !(isAdjective ((p.splitOn " ").getLastD "")) &&
    !(Fields.all.any fun (_, W) =>
      let ws := (p.splitOn " ").map fun w => Codes.ofString w.toLower
      let (h, noun, rest) := Compile.knownHead W [] ws
      noun && rest.isEmpty && !h.isEmpty) &&
    !(V.declaredPhrases.contains (Codes.ofString p.toLower))
  let ps := (cov.nouns.map String.toLower).filter ok
  let counted := ps.eraseDups.map fun p => (p, (ps.filter (· == p)).length)
  ((counted.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)).toList.take k).map (·.1)

open Lean (Json toJson) in
/-- The words of sentence `s` that no claim says, and the headings before it, for a record of the sentence. Nothing where there are none. -/
def passedJson (over : List PassedOver) (s : Nat) : List (String × Json) :=
  let here := over.filter (·.sentence == s)
  (match here.filter (!·.heading) with | [] => [] | ps => [("passedOver", toJson (ps.map (·.text)))]) ++
    (match here.filter (·.heading) with | [] => [] | ps => [("passedOverHeadings", toJson (ps.map (·.text)))])

open Lean (Json toJson) in
/-- The check as JSON, for tools: the findings, every sentence with its place, its
text and its outcome, the definitions and the claims with their readings, and the proofs. With
`prose`, a sentence without a reading has its `reason` (`proseReason`). -/
def checkJson (V : Vocab) (path : String) (src : SourceFiles) (d : Doc) (out : List String)
    (cov : Coverage) (taken readAs : List String := []) (prose : Bool := false) : Json := Id.run do
  let lines := src.lines.toList
  let all := (joinLines lines).toArray
  let starts := lineStarts lines
  let S := d.listed
  let O := d.outcomes.toArray
  let origin (l : Nat) : String × Nat := src.origin[l - 1]?.getD (path, l)
  let cs := V.printNames
  let gs := d.printNames
  let symbols := d.globNames
  let toks := if prose then sentenceToks lines else #[]
  let known : Std.HashSet String := if prose then knownWords V d else {}
  let over := d.passedOver all
  let mut sents : Array Json := #[]
  for s in [0:d.sentences.length] do
    let (ctx, a, b) := S[s]!
    let b := sentenceEnd all b
    let (l1, c1) := lineColAt starts a
    let (l2, c2) := lineColAt starts b
    let (f1, l1) := origin l1
    let (f2, l2) := origin l2
    let o : List (String × Json) := match O[s]? with
      | some (.failed e) => [("outcome", toJson "failed"), ("message", toJson (failedMessage e))]
      | some (.compiled ds ks) =>
        [("outcome", toJson "compiled"), ("definitions", toJson ds), ("claims", toJson ks)]
      | _ => [("outcome", toJson "prose")] ++
        (if prose then [("reason", toJson (proseReason known ctx (toks[s]?.getD [])))] else [])
    let base : List (String × Json) := [
      ("index", toJson s), ("file", toJson f1), ("line", toJson l1), ("column", toJson c1),
      ("endFile", toJson f2), ("endLine", toJson l2), ("endColumn", toJson c2),
      ("environment", toJson (kindString ctx.kind)), ("env", toJson ctx.env),
      ("label", toJson (Codes.toString ctx.label)), ("proves", toJson (Codes.toString (provesLabel ctx.proves))),
      ("text", toJson (Codes.toString (all.extract a b).toList))] ++
      -- (a sentence of the running text that is stated here again)
      (if ctx.standing then [("standing", toJson true)] else [])
    sents := sents.push (Json.mkObj (base ++ o ++ passedJson over s))
  let roleOf (r : Role) : String := match r with
    | .definition => "definition" | .statement _ => "statement" | .step _ => "proof step" | .text => "text"
  let claims : List Json := (List.range d.claims.length).map fun k =>
    let c := d.claims[k]!
    Json.mkObj <| d.attributionJson c.sent ++ [("index", toJson k), ("sentence", toJson c.sent), ("role", toJson (roleOf c.role)),
      ("reading", toJson (V.namedTypes (c.body.tex cs gs []))), ("premises", toJson c.premises),
      ("hypothesisSources", toJson c.hypothesisSources),
      ("cites", toJson (c.cites.map Codes.toString)), ("after", toJson (d.unreadBefore c.sent))]
  let defs : List Json := (List.range d.values.length).map fun i =>
    Json.mkObj [("index", toJson i), ("name", toJson (defName d i)), ("symbol", toJson (symbols.getD i "")),
      ("reading", toJson (V.definitionTex cs gs i d.values[i]!))]
  let proofs : List Json := d.proofs.map fun p =>
    Json.mkObj [("env", toJson p.env), ("proves", toJson (Codes.toString (provesLabel p.proves))),
      ("complete", toJson (p.complete && !p.steps.isEmpty)), ("steps", toJson p.steps)]
  let rows : List (String × Json) := cov.rows.map fun (k, a, b, p) =>
    (k, Json.mkObj [("compiled", toJson a), ("failed", toJson b), ("prose", toJson p)])
  return Json.mkObj [
    ("article", toJson path), ("leanify", toJson version), ("inputs", toJson src.inputs),
    ("skipped", toJson src.skipped), ("findings", Json.arr (out.map findingJson).toArray),
    ("sentences", Json.arr sents), ("definitions", Json.arr defs.toArray),
    ("claims", Json.arr claims.toArray), ("proofs", Json.arr proofs.toArray),
    ("coverage", Json.mkObj (rows ++ [("proofsTotal", toJson cov.proofs), ("proofsComplete", toJson cov.complete)])),
    ("notDefined", toJson (notDefinedHere V d)), ("takenAsGiven", toJson taken),
    ("readFromVocabulary", toJson readAs),
    ("nounCandidates", toJson (nounCandidates V cov 1000))]

/-- The names of notions, as an author writes them. -/
def declaredNames (ds : List Declared) : List String :=
  (ds.map fun d => (Codes.toString ((d.words.intersperse [32]).flatten)).replace " - " "-").eraseDups

/-- Compile the article at `path` natively, with the files it inputs, and print its
diagnostics (as JSON with `json`). Returns the number of sentences that failed to
compile. -/
def checkArticle (V : Vocab) (path : System.FilePath) (prose claims : Bool := false)
    (json : Bool := false) (defined : Bool := false) (extra : List Declared := [])
    (definitions : Bool := false) (listEntries : Bool := false) : IO Nat := do
  let src ← readSource path
  let lines := src.lines.toList
  -- the notions that the article declares in its preamble (and those of `--notions`)
  let before := ((V.forArticle lines).declare extra).declaredPhrases.map Codes.toString
  -- (an entry of `notions` that the vocabulary has keeps the meaning of the vocabulary)
  let entries := (Declared.ofPreamble (lines.take ((lines.findIdx? isBeginDocument).getD lines.length))).1 ++ extra
  let had := (entries.foldl (fun (acc : Vocab × List Declared) e =>
    let W := acc.1.declareOne e
    if W.nouns.length == acc.1.nouns.length && W.mods.length == acc.1.mods.length then (acc.1, acc.2 ++ [e])
    else (W, acc.2)) (V, [])).2
  -- (and those that it defines in sentences that are not read: taken as given)
  let read := readArticle V lines extra
  let (own, readAs) := (read.map fun r => (r.own, r.known)).getD ([], [])
  let V := (read.map (·.vocab)).getD V
  -- (named apart from the notions that the article does not define at all)
  let ownNames := ((V.declaredPhrases.map Codes.toString).filter (!before.contains ·)).map (·.replace " - " "-")
  let k := (lines.findIdx? isBeginDocument).getD lines.length
  let bad := (Declared.ofPreamble (lines.take k)).2
  let notionsLine := ((lines.take k).findIdx? fun l => (Codes.toString l).contains "notions" || (Codes.toString l).contains "quantities").getD 0
  unless had.isEmpty || json do
    let (file, l) := src.origin[notionsLine]?.getD (path.toString, notionsLine + 1)
    let ws := had.map fun e => s!"\"{Codes.toString ((e.words.intersperse [32]).flatten)}\""
    IO.println s!"{file}:{l}:1: warning: notions: the vocabulary has {String.intercalate ", " ws} already: its meaning is used, and naming it here has no effect"
  unless bad.isEmpty || json do
    let l := notionsLine
    let (file, l) := src.origin[l]?.getD (path.toString, l + 1)
    IO.println s!"{file}:{l}:1: warning: notions: {String.intercalate ", " (bad.map fun e => s!"\"{Codes.toString e}\"")} not read: an entry is a noun in words of letters, with its plural in parentheses if it is irregular (notions=\{graph, finite graph, vertex (vertices)}, quantities=\{degree})"
  match read.map (·.doc) with
  | none =>
    IO.eprintln s!"{path}: error: the article could not be read (no \\begin\{document}, or unbalanced math)"
    pure 1
  | some d =>
    let origin (l : Nat) : String × Nat := src.origin[l - 1]?.getD (path.toString, l)
    let (out, cov) := diagnostics V path.toString lines d prose (claims || defined || definitions) origin defined definitions
    let name (d : Declared) : String := Codes.toString ((d.words.intersperse [32]).flatten) |>.replace " - " "-"
    let readAs := declaredNames readAs
    if json then
      IO.println (checkJson V path.toString src d out cov (own.map name) readAs prose).compress
    else
      for l in out do IO.println l
      IO.println s!"{path}: {d.globs.length} definitions, {d.claims.length} claims\n{cov.render}"
      -- the claims whose context is not read completely
      match d.openContext.length with
      | 0 => pure ()
      | 1 => IO.println s!"{path}: 1 of the {d.claims.length} claims follows a sentence of its result or proof that is not read: its reading may lack a hypothesis, or keep one that has ended (--claims names it)"
      | n => IO.println s!"{path}: {n} of the {d.claims.length} claims follow a sentence of their result or proof that is not read: their readings may lack a hypothesis, or keep one that has ended (--claims names them)"
      match passedCount (d.passedOver (joinLines lines).toArray) with
      | 0 => pure ()
      | n => IO.println s!"{path}: {n} {if n == 1 then "sentence has" else "sentences have"} words that no claim says (named above)"
      -- the notions of definitions that are not read
      unless own.isEmpty do
        IO.println s!"{path}: defined here in sentences that are not read, and taken as given (what is stated about them is read, and holds whatever they mean): {String.intercalate ", " (own.map name)}"
      -- (and those that the vocabulary has: its meaning is used, not the article's)
      unless readAs.isEmpty do
        IO.println s!"{path}: defined here in sentences that are not read, and read with the meaning of the vocabulary (compare the two): {String.intercalate ", " readAs}"
      -- what the article uses without defining it, and what it could declare so
      match (notDefinedHere V d).filter (!ownNames.contains ·) with
      | [] => pure ()
      | ns => IO.println s!"{path}: not defined here (a kind of object among them is assumed to have an element): {String.intercalate ", " ns}"
      -- the results quoted from the literature, which the article assumes
      match (quotedResults d) with
      | [] => pure ()
      | ls => IO.println s!"{path}: quoted from the literature and not proved here (assumed): {String.intercalate ", " ls}"
      -- (`--entries`: what to review of the vocabulary)
      if listEntries then
        for (name, lean) in usedEntries V d do
          IO.println s!"{path}: from the vocabulary: {lean}{if name.isEmpty then "" else s!" ({name})"}"
      match nounCandidates V cov with
      | [] => pure ()
      | ns => IO.println s!"{path}: nouns without a reading: {String.intercalate ", " ns} (to use a noun without defining it: \\usepackage[notions=\{…}]\{leanify}, docs/writing.md)"
      -- the files read with the article (`leanify.sty` checks them for changes)
      unless src.inputs.isEmpty do
        IO.println s!"{path}: inputs: {String.intercalate ", " src.inputs.toList}"
      unless src.skipped.isEmpty do
        IO.println s!"{path}: not read: {String.intercalate ", " src.skipped.toList} (input, but not a .tex file of the article)"
    pure (d.outcomes.filter (fun o => match o with | .failed _ => true | _ => false)).length

/-! ## Which fields of the vocabulary an article needs

A field is a library of words and notations (`\usepackage[vocab=markov]{leanify}`). Which
fields an article needs is not guessed from its words: every field is tried on the
article, and the fields that make Leanify read more of its sentences are named, the one
that reads the most first, then the one that adds the most to it, and so on. -/

/-- The sentences of the article that are read with the vocabulary (compiled), by index. -/
def readWith (V : Vocab) (lines : List (List Nat)) (extra : List Declared) : Option (List Nat) :=
  (readArticle V lines extra).map fun r =>
    (r.doc.outcomes.zipIdx.filter fun (o, _) => match o with | .compiled _ _ => true | _ => false).map (·.2)

/-- What the option `vocab` of `\usepackage[…]{leanify}` in the preamble says, also where the
options stand on several lines. Nothing: the preamble names no field. -/
def preambleVocab (lines : List (List Nat)) : List String :=
  let k := (lines.findIdx? isBeginDocument).getD lines.length
  (Declared.entriesOf (lines.take k) w!"vocab").map fun n =>
    String.ofList ((Codes.toString n).toList.filter (· != ' '))

/-- The fields named by the option `vocab` of `\usepackage[…]{leanify}` in the preamble. -/
def preambleFields (lines : List (List Nat)) : List String :=
  (preambleVocab lines).filter (· != "core")

/-- The fields of an article that names none (`Fields.default`), from its text without comments. -/
def defaultFields (lines : List (List Nat)) : List String :=
  let k := (lines.findIdx? isBeginDocument).getD 0
  -- (what stands after a `%` is a comment, but after `\%`)
  let rec printed : List Nat → List Nat
    | 92 :: c :: r => 92 :: c :: printed r
    | 37 :: _ => []
    | c :: r => c :: printed r
    | [] => []
  Fields.default ("\n".intercalate ((lines.drop k).map fun l => Codes.toString (printed l)))

/-- `leanify fields`: the fields that read more of the article than `fs` (the fields it
names now), greedily, at most `k` of them. -/
def suggestFields (path : System.FilePath) (given : Option (List String)) (extra : List Declared := [])
    (k : Nat := 4) : IO Nat := do
  let src ← readSource path
  let lines := src.lines.toList
  let named := given.getD (preambleFields lines)
  -- (a bundle of the preamble stands for its fields)
  let now := Fields.expand named
  let voc (fs : List String) : Vocab :=
    if fs == ["unitsquare"] then UnitSquare.withCore else if fs.isEmpty then Vocab.core else Fields.select fs
  match readWith (voc now) lines extra with
  | none =>
    IO.eprintln s!"{path}: error: the article could not be read (no \\begin\{document}, or unbalanced math)"
    pure 1
  | some base =>
    let total := ((compileArticle (voc now) lines).map (·.sentences.length)).getD 0
    let shown (fs : List String) := if fs.isEmpty then "the core vocabulary alone" else s!"vocab={String.intercalate "," fs}"
    IO.println s!"{path}: {base.length} of {total} sentences are read as mathematics with {shown named}"
    let mut cur := now
    let mut have_ := base.length
    let mut added : List (String × Nat) := []
    for _ in [0:k] do
      -- (a field that a named field includes adds nothing)
      let cands := Fields.names.filter fun f => !cur.contains f &&
        !(cur.any fun g => ((Fields.includes.lookup g).getD []).contains f)
      let gains := cands.filterMap fun f =>
        (readWith (voc (cur ++ [f])) lines extra).map fun r => (f, r.length)
      match gains.foldl (fun best (f, n) => match best with
          | some (_, m) => if n > m then some (f, n) else best
          | none => some (f, n)) none with
      | some (f, n) =>
        if n > have_ then
          added := added ++ [(f, n - have_)]
          -- (a field that includes fields named so far replaces them)
          cur := (cur.filter fun g => !((Fields.includes.lookup f).getD []).contains g) ++ [f]
          have_ := n
        else break
      | none => break
    -- (an article that names no field is read with all of them)
    if given.isNone && named.isEmpty then
      IO.println s!"(the article names no field, so it is read with the bundle {String.intercalate "," (defaultFields lines)}; \
        naming the fields below instead keeps its reading the same when the vocabulary grows)"
    if added.isEmpty then
      IO.println s!"{path}: no other field of the vocabulary reads more of it. What is not read is a wording \
        (docs/writing.md lists the forms that are read) or a notion that no field has \
        (\\usepackage[notions=\{…}]\{leanify} declares it): `leanify check` names each."
      pure 0
    else
      for (f, n) in added do
        IO.println s!"  {f}: {n} more sentence{if n == 1 then "" else "s"}"
      -- (the fields of the article by the names it used, and the new ones)
      let kept := named.filter fun n => (Fields.expand [n]).any cur.contains
      let fresh := cur.filter fun f => !(Fields.expand kept).contains f
      let line := kept ++ fresh
      IO.println s!"{path}: {have_} of {total} with \\usepackage[vocab=\{{String.intercalate "," line}}]\{leanify}"
      -- a bundle that has all the new fields and more of the same area
      -- (the smallest such bundle: a realm before `math`, an area before its realm)
      let fits := Fields.bundles.filter fun (_, ms) => fresh.length ≥ 2 && fresh.all (Fields.expand ms).contains
      let fits := fits.mergeSort fun a b => (Fields.expand a.2).length ≤ (Fields.expand b.2).length
      match fits with
      | (b, _) :: _ =>
        if b == "math" then
          IO.println s!"(these fields are in different realms; vocab=\{{String.intercalate "," (kept ++ [b])}} has them and every other field)"
        else
          IO.println s!"(the bundle {b} has {String.intercalate ", " fresh} and the other fields of its area: vocab=\{{String.intercalate "," (kept ++ [b])}})"
      | [] => pure ()
      IO.println s!"(a field changes how words are read: compare the readings with `leanify check {path} --vocab \
        {String.intercalate "," line} --claims`; docs/libraries.md lists the fields)"
      pure 0

end Leanify
