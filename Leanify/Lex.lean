import Leanify.Codes

/-! # Lexing TeX source

A total lexer from code points to tokens. It distinguishes text mode from math
mode, expands the article's own parameterless `\newcommand` macros, reads
labels, references and citations, and records the source offset of every token.
Typesetting-only material (spacing, delimiter sizes, emphasis) is dropped.
Anything it does not understand becomes an ordinary token, so that the grammar,
not the lexer, decides whether a sentence has a mathematical reading. -/
namespace Leanify

inductive RefKind where
  | label | ref | eqref | cite
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Tok where
  | word (w : Codes)
  | punct (c : Nat)
  | par
  | mopen | mclose
  | mvar (c : Nat)
  | mnum (n : Nat)
  | msym (c : Nat)
  | cmd (name : Codes)
  | csym (c : Nat)
  | lbrace | rbrace
  | begin (env : Codes)
  | finish (env : Codes)
  | ref (kind : RefKind) (arg : Codes)
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

structure PTok where
  tok : Tok
  pos : Nat
  math : Bool
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

abbrev Macros := List (Codes × Codes)

namespace Lex

def isLetter (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def isSpace (c : Nat) : Bool := c == 32 || c == 9 || c == 13 || c == 10 || c == 126
/-- Letters of text words: ASCII letters, digits, apostrophes and accented Latin letters. -/
def isWordChar (c : Nat) : Bool :=
  isLetter c || isDigit c || c == 39 || c == 8217 || (192 ≤ c && c ≤ 591)

def takeWhile (p : Nat → Bool) : Codes → Codes × Codes
  | [] => ([], [])
  | c :: cs => if p c then let (a, b) := takeWhile p cs; (c :: a, b) else ([], c :: cs)

/-- The letter with a TeX accent (`\"o` is `ö`, `\'e` is `é`), for the accents and letters
of the names in mathematical prose. -/
def accented (accent letter : Nat) : Option Nat :=
  let table : List (Nat × List (Nat × Nat)) := [
    (34, [(97, 228), (111, 246), (117, 252), (65, 196), (79, 214), (85, 220), (101, 235), (105, 239)]),
    (39, [(97, 225), (101, 233), (105, 237), (111, 243), (117, 250), (121, 253), (99, 263), (110, 324),
      (115, 347), (122, 378), (69, 201)]),
    (96, [(97, 224), (101, 232), (105, 236), (111, 242), (117, 249)]),
    (94, [(97, 226), (101, 234), (105, 238), (111, 244), (117, 251)]),
    (126, [(110, 241), (97, 227), (111, 245)])]
  (table.lookup accent).bind (·.lookup letter)

/-- A word of the text, with the letters that TeX accents make (`M\"obius` is `Möbius`,
`Erd\H{o}s` is not read): the word, the rest, and the number of characters read. -/
def accentedWord : Nat → Codes → Codes → Nat → Codes × Codes × Nat
  | 0, cs, acc, n => (acc.reverse, cs, n)
  | f + 1, cs, acc, n =>
    match cs with
    | 92 :: a :: 123 :: l :: 125 :: rest =>
      match accented a l with
      | some c => accentedWord f rest (c :: acc) (n + 5)
      | none => (acc.reverse, cs, n)
    | 92 :: a :: l :: rest =>
      match accented a l with
      | some c => accentedWord f rest (c :: acc) (n + 3)
      | none => (acc.reverse, cs, n)
    | c :: rest => if isWordChar c then accentedWord f rest (c :: acc) (n + 1) else (acc.reverse, cs, n)
    | [] => (acc.reverse, cs, n)

/-- Read a balanced `{...}` group (the opening brace already consumed). -/
def group : Nat → Nat → Codes → Codes → Option (Codes × Codes × Nat)
  | 0, _, _, _ => none
  | _ + 1, _, [], _ => none
  | f + 1, depth, c :: cs, acc =>
    if c == 92 then
      match cs with
      | d :: ds => group f depth ds (d :: c :: acc)
      | [] => none
    else if c == 123 then group f (depth + 1) cs (c :: acc)
    else if c == 125 then
      if depth == 0 then some (acc.reverse, cs, acc.length + 1) else group f (depth - 1) cs (c :: acc)
    else group f depth cs (c :: acc)

/-- The words and the formulas of `\text{for all $x\in A$ and $y\in B$}` in a formula: `\text{for all }x\in A\text{ and }y\in B`. -/
def textGroups : Nat → List PTok → Option (List PTok)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, t :: ts =>
    let isText (p : PTok) : Bool := match p.tok with | .word _ | .punct _ => true | _ => false
    if t.tok == .mopen then
      let body := ts.takeWhile (·.tok != .mclose)
      match ts.drop body.length with
      | _ :: rest => (textGroups f rest).map (body ++ ·)
      | [] => none
    else if isText t then
      let ws := t :: ts.takeWhile isText
      let last := (ws.getLast?.map (·.pos)).getD t.pos
      (textGroups f (ts.drop (ws.length - 1))).map fun r =>
        ⟨.cmd w!"text", t.pos, true⟩ :: ⟨.lbrace, t.pos, true⟩ :: ws.map (fun p => { p with math := true }) ++ ⟨.rbrace, last, true⟩ :: r
    else none

/-- Skip whitespace, returning the number of skipped code points. -/
def spaces : Codes → Codes × Nat
  | c :: cs => if isSpace c then let (r, n) := spaces cs; (r, n + 1) else (c :: cs, 0)
  | [] => ([], 0)

/-- An optional `[...]` argument (without nesting), skipped. -/
def optArg : Codes → Codes × Nat
  | 91 :: cs =>
    let (a, b) := takeWhile (· != 93) cs
    match b with
    | 93 :: r => (r, a.length + 2)
    | _ => (91 :: cs, 0)
  | cs => (cs, 0)

def wDisplayEnvs : List Codes :=
  [w!"equation", w!"equation*", w!"align", w!"align*", w!"gather", w!"gather*", w!"multline",
   w!"multline*", w!"displaymath"]
def wListEnvs : List Codes := [w!"enumerate", w!"itemize", w!"description"]
/-- Environments of drawings, diagrams and verbatim text, skipped to their end (also inside a
display: `\[\begin{tikzcd}…\end{tikzcd}\]`, `\begin{CD}…\end{CD}`). -/
def wSkipEnvs : List Codes :=
  [w!"tikzpicture", w!"pgfpicture", w!"picture", w!"tikzcd", w!"verbatim", w!"lstlisting",
   w!"minted", w!"comment", w!"CD", w!"xy", w!"pspicture", w!"circuitikz"]
def wDropText : List Codes :=
  [w!"emph", w!"textit", w!"textbf", w!"textup", w!"noindent", w!"centering", w!"medskip",
   w!"smallskip", w!"bigskip", w!"par", w!"newline", w!"protect", w!"relax", w!"null",
   w!"leavevmode", w!"sloppy", w!"fussy", w!"indent", w!"hfill", w!"vfill", w!"allowbreak",
   w!"linebreak", w!"nolinebreak", w!"pagebreak", w!"nopagebreak", w!"goodbreak", w!"newpage",
   w!"clearpage", w!"raggedright", w!"raggedleft", w!"scriptsize", w!"footnotesize", w!"small",
   w!"normalsize", w!"large", w!"normalfont", w!"itshape", w!"bfseries", w!"upshape"]
/-- Layout commands that are dropped with their argument: `\color{magenta}`,
`\marginpar{…}`; of `\textcolor{red}{text}`, the text stays. -/
def wDropArg : List Codes := [w!"color", w!"textcolor", w!"marginpar", w!"marginnote", w!"pagecolor", w!"footnote",
  w!"index", w!"tikzset"]
/-- Text in white is not printed for the reader, and it is not read as if it were
(`\textcolor{white}{Suppose that $1=2$.}`): the command stays, and its sentence is not read. -/
def whiteColor (name : Codes) (rest : Codes) : Bool :=
  (name == w!"color" || name == w!"textcolor") &&
  match (optArg rest).1 with
  | 123 :: r => match group 100000 0 r [] with
    | some (c, _, _) => (c.filter (· != 32)).map (fun d => if 65 ≤ d && d ≤ 90 then d + 32 else d) == w!"white"
    | none => false
  | _ => false
def wDropMath : List Codes :=
  [w!"bigl", w!"bigr", w!"Bigl", w!"Bigr", w!"biggl", w!"biggr", w!"big", w!"Big", w!"left",
   w!"right", w!"displaystyle", w!"textstyle", w!"limits", w!"nolimits", w!"notag", w!"nonumber",
   w!"bigg", w!"Bigg", w!"bigm", w!"Bigm", w!"biggm", w!"Biggm", w!"middle", w!"rm", w!"sf", w!"protect",
   -- (sizes and struts in a formula are layout)
   w!"large", w!"Large", w!"LARGE", w!"huge", w!"Huge", w!"small", w!"tiny", w!"scriptsize", w!"footnotesize",
   w!"normalsize", w!"scriptstyle", w!"scriptscriptstyle", w!"strut", w!"mathstrut"]

/-- The old font switches of a formula (`\cal M`, `{\bf x}`, `\Bbb R`) as the font commands
they stand for (`\mathcal{M}`). -/
def oldFont (n : Codes) : Option Codes :=
  if n == w!"cal" then some w!"mathcal"
  else if n == w!"bf" then some w!"mathbf"
  else if n == w!"Bbb" then some w!"mathbb"
  else if n == w!"frak" then some w!"mathfrak"
  else if n == w!"scr" then some w!"mathscr"
  else if n == w!"it" || n == w!"mit" then some w!"mathit"
  else none

/-- A TeX dimension after a spacing command (`\mkern-2mu`, `\kern 1pt`): the text after it
and its length (`0` and the text itself when there is none). -/
def dimen (cs : Codes) : Codes × Nat :=
  let r := cs.dropWhile (· == 32)
  let a := cs.length - r.length
  let (r, b) := match r with
    | 45 :: t => (t, 1)
    | 43 :: t => (t, 1)
    | _ => (r, 0)
  let num := r.takeWhile fun c => isDigit c || c == 46
  let r := r.drop num.length
  let unit := (r.takeWhile isLetter).take 2
  if num.isEmpty then (cs, 0) else (r.drop unit.length, a + b + num.length + unit.length)
/-- Commands of formulas that are another spelling of a symbol the grammar reads:
`\colon` is `:`, `\leqslant` is `\le`, `\lvert` is `|`, `\triangleq` is `\coloneqq`. -/
def mathAlias (n : Codes) : Option Tok :=
  if n == w!"colon" then some (.msym 58)
  -- other spellings of `\coloneqq` (`:=` is read where the characters are lexed)
  else if n == w!"colonequals" || n == w!"triangleq" then some (.cmd w!"coloneqq")
  else if n == w!"leqslant" || n == w!"leqq" then some (.cmd w!"le")
  else if n == w!"geqslant" || n == w!"geqq" then some (.cmd w!"ge")
  else if n == w!"lvert" || n == w!"rvert" || n == w!"vert" then some (.msym 124)
  else if n == w!"rightarrow" || n == w!"longrightarrow" then some (.cmd w!"to")
  else if n == w!"coloneq" || n == w!"defeq" then some (.cmd w!"coloneqq")
  else if n == w!"backslash" || n == w!"smallsetminus" then some (.cmd w!"setminus")
  -- (fonts that name a symbol as `\mathcal` and `\mathbb` do, and other spellings of a relation)
  else if n == w!"EuScript" || n == w!"mathpzc" || n == w!"mathbcal" then some (.cmd w!"mathcal")
  else if n == w!"mathds" || n == w!"mathbbm" || n == w!"mathbbb" then some (.cmd w!"mathbb")
  else if n == w!"pmb" then some (.cmd w!"mathbf")
  else if n == w!"thicksim" then some (.cmd w!"sim")
  -- (the dots of `amsmath` for a list, and those between the signs of a sum or a product)
  else if n == w!"dotsc" || n == w!"dotso" then some (.cmd w!"ldots")
  else if n == w!"dotsb" || n == w!"dotsm" || n == w!"dotsi" then some (.cmd w!"cdots")
  else if n == w!"lbrace" then some (.csym 123)
  else if n == w!"rbrace" then some (.csym 125)
  else none

/-- References that print the kind of what they refer to (`\cref{l}` is `Lemma 2.1`). -/
def wSelfRefs : List Codes := [w!"cref", w!"Cref", w!"autoref", w!"Autoref"]
/-- Commands whose braced arguments are layout or metadata, skipped with the command kept. -/
def wSkipArgs : List Codes :=
  [w!"section", w!"subsection", w!"subsubsection", w!"section*", w!"caption", w!"includegraphics",
   w!"bibliographystyle", w!"bibliography", w!"vspace", w!"hspace", w!"thanks", w!"title",
   w!"author", w!"date", w!"address", w!"email", w!"keywords", w!"maketitle", w!"Needspace",
   w!"texorpdfstring", w!"tag", w!"tag*"]

/-! ### Theorem environments

Articles declare their own result environments: `\newtheorem{thm}{Theorem}`,
`\newtheorem{lem}[thm]{Lemma}`, `\newtheorem*{claim*}{Claim}`. The lexer reads
`\begin{thm}` as `\begin{theorem}`: the printed name decides the kind. A claim, a
fact or an observation is read as a lemma, a statement proved where it stands; a
question, a problem or a hypothesis as a conjecture, a statement not asserted; an
assumption as a paragraph of the running text that a result can name; a
notation as a definition; a note, a heuristic or a principle as a remark. The
common abbreviations (`thm`, `lem`, `prop`, `cor`, `defn`, `rem`, …) are read the
same way when the preamble does not declare them, since they usually come from a
style file. The aliases are kept with the macros, under the environment name
prefixed by `{` (no command name starts with a brace). -/

/-- The words of a printed theorem name, and the kind of result they name. -/
def kindWords : List (Codes × Codes) :=
  [(w!"theorem", w!"theorem"), (w!"theorems", w!"theorem"),
   (w!"lemma", w!"lemma"), (w!"lemmas", w!"lemma"), (w!"sublemma", w!"lemma"), (w!"claim", w!"lemma"),
   (w!"fact", w!"lemma"), (w!"observation", w!"lemma"),
   (w!"proposition", w!"proposition"), (w!"corollary", w!"corollary"),
   (w!"definition", w!"definition"), (w!"definitions", w!"definition"), (w!"notation", w!"definition"),
   (w!"remark", w!"remark"), (w!"remarks", w!"remark"), (w!"note", w!"remark"),
   (w!"heuristic", w!"remark"), (w!"principle", w!"remark"),
   (w!"example", w!"example"), (w!"examples", w!"example"),
   (w!"conjecture", w!"conjecture"), (w!"question", w!"conjecture"), (w!"problem", w!"conjecture"),
   (w!"hypothesis", w!"conjecture"),
   -- (a paragraph of the running text with a label, `Segment.wAssumption`)
   (w!"assumption", w!"assumption"), (w!"assumptions", w!"assumption")]

/-- Abbreviated environment names, read when the preamble does not declare them. -/
def kindAbbrevs : List (Codes × Codes) :=
  [(w!"thm", w!"theorem"), (w!"theo", w!"theorem"), (w!"lem", w!"lemma"), (w!"lemm", w!"lemma"),
   (w!"lmm", w!"lemma"), (w!"prop", w!"proposition"), (w!"cor", w!"corollary"),
   (w!"coro", w!"corollary"), (w!"corr", w!"corollary"), (w!"defn", w!"definition"),
   (w!"defi", w!"definition"), (w!"dfn", w!"definition"), (w!"defin", w!"definition"),
   (w!"rem", w!"remark"), (w!"rmk", w!"remark"), (w!"ex", w!"example"), (w!"exa", w!"example"),
   (w!"exm", w!"example"), (w!"conj", w!"conjecture"), (w!"obs", w!"lemma"),
   (w!"ass", w!"assumption"), (w!"assu", w!"assumption"), (w!"assum", w!"assumption"), (w!"asm", w!"assumption")] ++ kindWords

def lower (c : Nat) : Nat := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- `non-abelian`, `non-zero`, `non-unital`: the word `non`, a hyphen and a word are one word in
lower case (`nonabelian`, `nonzero`, `nonunital`), and the rest of the tokens. The reader writes
a sentence so (`Doc.standardForms`), and `phrase!` a phrase of the vocabulary, so that the two
agree: `non-zero-divisor` is `nonzero-divisor` in both. -/
def nonJoin (ts : List PTok) : Option (Codes × List PTok) :=
  match ts with
  | n :: h :: x :: rest =>
    match n.tok, h.tok, x.tok with
    | .word v, .punct 45, .word w =>
      if !n.math && !x.math && v.map lower == w!"non" then some (w!"non" ++ w.map lower, rest) else none
    | _, _, _ => none
  | _ => none

/-- The letter runs of a printed name that are not command names, in lower case. -/
def nameWords : Codes → Bool → List Codes → Codes → List Codes
  | [], _, acc, cur => (if cur.isEmpty then acc else cur.reverse :: acc).reverse
  | c :: cs, cmd, acc, cur =>
    if isLetter c then
      if cmd then nameWords cs true acc cur else nameWords cs false acc (lower c :: cur)
    else
      let acc := if cur.isEmpty then acc else cur.reverse :: acc
      nameWords cs (c == 92) acc []

/-- The kind of result a printed theorem name names, if any. -/
def kindOf (printed : Codes) : Option Codes :=
  (nameWords printed false [] []).findSome? (fun w => kindWords.lookup w)

/-- The environment an article's environment name stands for: its declared alias,
an abbreviation, or the name itself (a starred result environment is the result). -/
def envAlias (macros : Macros) (env : Codes) : Codes :=
  -- Only a single, nullary control word with a literal display name as body.
  -- Keep the original token positions and the lengths of both delimiters.
  let env := match env with
    | 92 :: m =>
      if !m.isEmpty && m.all isLetter && (macros.lookup (0 :: m)).isNone then
        match macros.lookup m with
        | some b => if wDisplayEnvs.contains b then b else env
        | none => env
      else env
    | _ => env
  let base := if env.getLast? == some 42 then env.dropLast else env
  match macros.lookup (123 :: env) with
  | some k => k
  | none =>
    match macros.lookup (123 :: base) with
    | some k => k
    | none =>
      if kindWords.any (·.2 == base) then base
      else match kindAbbrevs.lookup base with
        | some k => if macros.any (·.1 == 123 :: base) then env else k
        | none => env

/-- One undelimited macro argument: a braced group, a control sequence or a
character, after spaces; with the number of code points read. -/
def readArg (cs : Codes) : Codes × Codes × Nat :=
  let (r, sp) := spaces cs
  match r with
  | 123 :: r' =>
    match group 100000 0 r' [] with
    | some (a, r'', n) => (a, r'', sp + 1 + n)
    | none => ([], r, sp)
  | 92 :: r' =>
    let (m, r'') := takeWhile isLetter r'
    if m.isEmpty then (92 :: r'.take 1, r'.drop 1, sp + 2) else (92 :: m, r'', sp + 1 + m.length)
  | c :: r' => ([c], r', sp + 1)
  | [] => ([], [], sp)

/-- The arguments of a macro of arity `k`, the first optional with default `d`. -/
def readArgs : Nat → Option Codes → Codes → List Codes × Codes × Nat
  | 0, _, cs => ([], cs, 0)
  | k + 1, some d, cs =>
    -- (a paired delimiter of `mathtools`, whose default is the marker `*`: `\abs*{x}` and
    -- `\abs[\Big]{x}` are `\abs{x}`, the star and the size say how large it is printed)
    let paired := d == [42]
    let (cs, st) : Codes × Nat := if paired then (match cs with | 42 :: r => (r, 1) | r => (r, 0)) else (cs, 0)
    let (r, sp) := spaces cs
    let (a, r', m) := match r with
      | 91 :: r1 => let (a, b) := takeWhile (· != 93) r1; (if paired then [] else a, b.drop 1, sp + a.length + 2)
      | _ => (if paired then [] else d, cs, 0)
    let (as, r'', m') := readArgs k none r'
    (a :: as, r'', st + m + m')
  | k + 1, none, cs =>
    let (a, r, m) := readArg cs
    let (as, r', m') := readArgs k none r
    (a :: as, r', m + m')

/-- The body of a macro with `#1`…`#9` replaced by its arguments (and `##` by `#`). -/
def substArgs (as : List Codes) (inCs : Bool := false) : Codes → Codes
  | [] => []
  | 35 :: 35 :: r => 35 :: substArgs as false r
  | 35 :: d :: r =>
    if 49 ≤ d && d ≤ 57 then
      -- (an argument after a control word does not join its name: `\else#1`)
      let a := as.getD (d - 49) []
      (if inCs && (match a.head? with | some c => isLetter c | none => false) then [32] else []) ++
        a ++ substArgs as false r
    else 35 :: substArgs as false (d :: r)
  | 92 :: c :: r => 92 :: c :: substArgs as (isLetter c) r
  | c :: r => c :: substArgs as (inCs && isLetter c) r

/-- A macro's expansion at a use: the body with its arguments, the rest of the
input and the number of code points the arguments took. -/
def expand (macros : Macros) (name body rest : Codes) : Codes × Codes × Nat :=
  match body with
  | 35 :: d :: b =>
    if 49 ≤ d && d ≤ 57 then
      let (as, r, k) := readArgs (d - 48) (macros.lookup (name ++ [35])) rest
      (substArgs as false b, r, k)
    else (body, rest, 0)
  | _ => (body, rest, 0)

/-- Sectioning commands. -/
def wSections : List Codes :=
  [w!"section", w!"section*", w!"subsection", w!"subsubsection", w!"paragraph"]

/-- The label of the result a section title such as `Proof of Theorem~\ref{l}`
or `The proof of \cref{l}` announces the proof of. -/
def proofOfTitle (title : Codes) : Option Codes :=
  let ws := nameWords title false [] []
  let opens := ws.take 2 == [w!"proof", w!"of"] || ws.take 2 == [w!"proofs", w!"of"] ||
    ws.take 3 == [w!"the", w!"proof", w!"of"]
  let rec findRef : Nat → Codes → Option Codes
    | 0, _ => none
    | _, [] => none
    | f + 1, c :: cs =>
      if c == 92 then
        let (m, r) := takeWhile isLetter cs
        if (m == w!"ref" || wSelfRefs.contains m) && r.head? == some 123 then
          some (takeWhile (· != 125) (r.drop 1)).1
        else findRef f r
      else findRef f cs
  if opens then findRef title.length title else none

/-- The commands of a font or a heading in which an article sets the word *Proof*. -/
def wTitleFonts : List Codes := [w!"textbf", w!"emph", w!"textit", w!"textsc", w!"textsl", w!"textsf", w!"underline", w!"paragraph", w!"subparagraph"]

/-- The marks at the end of a proof, which state nothing. An article's own definition of one (`\def\qed{\hfill$\Box$}`) is not expanded in its text. -/
def wEndMarks : List Codes := [w!"qed", w!"qedhere", w!"qedsymbol", w!"endproof"]

/-- The first letter of a title, without its commands. -/
def titleLetter : Codes → Bool → Option Nat
  | [], _ => none
  | c :: cs, cmd => if isLetter c then (if cmd then titleLetter cs true else some c) else titleLetter cs (c == 92)

/-- The kinds of results that a title names, `Proof of Lemma 2`. -/
def wTitleKinds : List Codes := [w!"theorem", w!"theorems", w!"lemma", w!"lemmas", w!"lemmata", w!"proposition", w!"propositions", w!"corollary", w!"corollaries",
  w!"claim", w!"claims", w!"thm", w!"lem", w!"prop", w!"cor"]

/-- Whether the words of a title announce a proof: `Proof`, `Proof sketch`, `Idea of the proof`, `Proof of Theorem 2`, `Proof of \cref{l}`; not `Proof strategy`. -/
def announcesProof (title : Codes) : Bool :=
  let sorts : List Codes := [w!"sketch", w!"idea", w!"outline"]
  (titleLetter title false).any (fun c => 65 ≤ c && c ≤ 90) &&
  match nameWords title false [] [] with
  | [a] => a == w!"proof"
  | [a, b] => a == w!"proof" && sorts.contains b
  | a :: b :: rest =>
    if sorts.contains a then b == w!"of" && (rest == [w!"proof"] || rest == [w!"the", w!"proof"])
    else a == w!"proof" && b == w!"of" &&
      ((proofOfTitle title).isSome || (rest.dropWhile [w!"the", w!"main"].contains).head?.any wTitleKinds.contains)
  | [] => false

/-- `Proof.`, `Proof of Theorem~\ref{l}.` without a font: the title with its period or colon, and the text behind it. No other words may stand in it. -/
def bareTitle : Nat → Codes → Codes → Option (Codes × Codes)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | f + 1, c :: cs, acc =>
    if (c == 46 || c == 58) && cs.head?.all isSpace then
      let title := acc.reverse
      let front := title.takeWhile (· != 92)
      let behind := title.drop front.length
      if (nameWords front false [] []).all (fun w => wTitleKinds.contains w || [w!"proof", w!"of", w!"the", w!"main", w!"sketch", w!"idea", w!"outline"].contains w) &&
          (behind.isEmpty || (behind.getLast? == some 125 && (behind.drop 1).all (· != 92))) then some (title ++ [c], cs) else none
    else if c == 36 then none else bareTitle f cs (c :: acc)

/-- The heading of a proof that the article writes without the environment, at the beginning of `cs`: `\textbf{Proof.}`, `{\bf Proof of Theorem~\ref{l}.}`,
`\emph{Proof}:`, `\paragraph{Proof}`, and, if `bare`, `Proof.` The place of its title, the title, the text behind the heading, and the length of the heading. -/
def proofHeading (bare : Bool) (cs : Codes) : Option (Nat × Codes × Codes × Nat) :=
  let inGroup (off : Nat) (r : Codes) (named : Bool) : Option (Nat × Codes × Codes × Nat) :=
    match group 100000 0 r [] with
    | some (inner, after, k) =>
      if !announcesProof inner then none else
      let last := (inner.reverse.dropWhile fun c => isSpace c || c == 125).head?
      if named || last.any [46, 58, 45].contains then some (off, inner, after, off + k) else
      match after with
      | 46 :: r => some (off, inner ++ [46], r, off + k + 1)
      | 58 :: r => some (off, inner ++ [58], r, off + k + 1)
      -- (`\textbf{Proof} We have …`, not `\emph{Proof} is a word`)
      | _ => if (after.dropWhile isSpace).head?.any (fun c => c != 44 && !(97 ≤ c && c ≤ 122)) then some (off, inner, after, off + k) else none
    | none => none
  match cs with
  | 92 :: r =>
    let (name, r1) := takeWhile isLetter r
    if !wTitleFonts.contains name then none else
    let sp := (r1.takeWhile fun c => c == 42 || c == 32).length
    match r1.drop sp with
    | 123 :: r2 => inGroup (name.length + sp + 2) r2 (name == w!"paragraph" || name == w!"subparagraph")
    | _ => none
  | 123 :: r => inGroup 1 r false
  | _ => if !bare then none else match bareTitle 90 cs [] with
    | some (title, after) => if announcesProof title then some (0, title, after, title.length) else none
    | none => none

/-- Whether a heading may stand here: the tokens so far, the latest first, end a paragraph or an environment, with nothing but space behind it. -/
def atHeading : Nat → List PTok → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, t :: r => match t.tok with
    | .par => true
    | .begin e => !t.math && e != w!"@proofhand"
    | .finish _ => !t.math
    | .cmd n => (n == w!"vspace" || n == w!"hspace") && atHeading f r
    | .ref .label _ => atHeading f r
    | _ => false

/-- The tokens so far end a paragraph (or open a proof). -/
def afterPar (out : List PTok) : Bool :=
  match out with
  | [] => true
  | ⟨.par, _, _⟩ :: _ => true
  | ⟨.begin e, _, _⟩ :: _ => e == w!"proof"
  | _ => false

/-- A group `{WORDS.}` of words that ends with a period, without math. -/
def paraHeading (rest : Codes) : Bool :=
  match rest with
  | 123 :: r =>
    match group 100000 0 r [] with
    | some (inner, _, _) =>
      let t := (inner.reverse.dropWhile (· == 32)).reverse
      !t.isEmpty && t.getLast? == some 46 && !inner.contains 36 && !inner.contains 92
    | none => false
  | _ => false

/-- The title of `\paragraph{Case 1.}` where it is that of a case or a step of a proof: the text from the title on, with a period in place of the closing brace, and the
number of code points before it. -/
def caseTitle (rest : Codes) : Option (Codes × Nat) :=
  let k := (rest.takeWhile fun c => c == 42 || c == 32).length
  match rest.drop k with
  | 123 :: r => match group 100000 0 r [] with
    | some (inner, r', _) =>
      let low (c : Nat) : Nat := if 65 ≤ c && c ≤ 90 then c + 32 else c
      let word (t : Codes) : Codes × Codes :=
        let t := t.dropWhile (· == 32)
        ((t.takeWhile isLetter).map low, t.dropWhile isLetter)
      let (w, t) := word inner
      let (w2, _) := word t
      let next := (t.dropWhile (· == 32)).head?
      let numbered : Bool := next.any (fun c => (48 ≤ c && c ≤ 57) || c == 36 || c == 40) ||
        [w!"one", w!"two", w!"three", w!"four", w!"i", w!"ii", w!"iii", w!"iv", w!"a", w!"b", w!"c", w!"d"].contains w2
      let named : Bool := ([w!"case", w!"subcase", w!"step"].contains w && numbered) || ([w!"base", w!"initial"].contains w && w2 == w!"case") ||
        ([w!"induction", w!"inductive"].contains w && [w!"step", w!"base", w!"start"].contains w2)
      let last := (inner.reverse.dropWhile (· == 32)).head?
      -- (a command only in a formula, `\paragraph{Case $x\ge0$}`)
      if named && (!inner.contains 92 || inner.contains 36) then some (inner ++ (if last == some 46 || last == some 58 then 32 else 46) :: r', k + 1) else none
    | none => none
  | _ => none

/-- A group `{$x\ge0$.}` of formulas that ends with a period, with `and`, `or` and commas between them, and with a mark in front of them (`(i)`). -/
def formulaHeading (rest : Codes) : Bool :=
  match rest with
  | 123 :: r =>
    match group 100000 0 r [] with
    | some (inner, _, _) =>
      let trim (t : Codes) : Codes := ((t.dropWhile (· == 32)).reverse.dropWhile (· == 32)).reverse
      -- (the text outside the formulas)
      let rec outside : Bool → List Codes → List Codes
        | _, [] => []
        | out, t :: ts => (if out then [trim t] else []) ++ outside (!out) ts
      let parts := inner.splitOn 36
      match outside true parts with
      | first :: more =>
        parts.length ≥ 3 && parts.length % 2 == 1 && more.getLast? == some [46] &&
          (first.isEmpty || (first.head? == some 40 && first.getLast? == some 41 && first.length ≤ 6)) &&
          more.dropLast.all [w!"and", w!"or", [44], w!", and", w!", or"].contains
      | [] => false
    | none => false
  | _ => false

/-- Directly after `\item` (or `\item[…]`), and after a `\label{…}` there: the emitted
tokens, latest first. -/
def afterItem (out : List PTok) : Bool :=
  let out := match out with
    | ⟨.ref .label _, _, _⟩ :: r => r
    | r => r
  match out with
  | ⟨.cmd i, _, _⟩ :: _ => i == w!"item"
  | ⟨.punct 93, _, _⟩ :: rest =>
    match rest.dropWhile (fun p => p.tok != .cmd w!"item" && p.tok != .par) with
    | ⟨.cmd i, _, _⟩ :: _ => i == w!"item" && (rest.takeWhile (·.tok != .cmd w!"item")).length ≤ 8
    | _ => false
  | _ => false

/-- Words that join an item of a list with the others, or say when it holds: `\item[Either] … \item[Or] …`, `\item[If] … \item[Then] …`. -/
def joiningWords : List Codes := [w!"either", w!"or", w!"neither", w!"nor", w!"and", w!"but", w!"if", w!"iff", w!"then", w!"else", w!"otherwise", w!"unless", w!"except",
  w!"not", w!"only", w!"when", w!"whenever", w!"while", w!"whereas", w!"where", w!"for", w!"case", w!"cases", w!"suppose", w!"assume", w!"assuming", w!"let", w!"given",
  w!"since", w!"because", w!"provided", w!"thus", w!"hence", w!"therefore", w!"so"]

/-- Whether the label of an item is such a word, also `(or)` and `Or.`: it is a word of the text, and no name of the item (`Compile.joinedLabel`). -/
def joinsItems (label : Codes) : Bool :=
  let r := label.dropWhile w!"().:,-* ".contains
  joiningWords.contains (((r.reverse.dropWhile w!"().:,-* ".contains).reverse).map lower)

/-- The heading in the optional argument of `\item`, which ends with a period:
`[\emph{Monotonicity.}]`, `[\textbf{Step 1.}]`, `[Title.]`, `[\emph{Case $x\ge0$.}]`. Its
offset in the text, its text (without the font), the text after `]` and the number of code
points through `]`. -/
def itemTitle (rest : Codes) : Option (Nat × Codes × Codes × Nat) :=
  let (r, sp) := spaces rest
  match r with
  | 91 :: r1 =>
    let (inner, r2) := takeWhile (· != 93) r1
    match r2 with
    | 93 :: after =>
      let (lead, sp2) := spaces inner
      let fonts := [w!"\\emph{", w!"\\textit{", w!"\\textbf{"]
      let (off, core) := match fonts.find? (·.isPrefixOf lead) with
        | some fo =>
          let body := lead.drop fo.length
          let t := (body.reverse.dropWhile isSpace).reverse
          if t.getLast? == some 125 then (sp2 + fo.length, t.dropLast) else (0, [92])
        | none => (0, inner)
      let t := (core.reverse.dropWhile isSpace).reverse
      -- (`\item[If.]`, `\item[Only if.]`: the heading of a direction)
      if t.getLast? == some 46 && t.any isLetter && (!joinsItems t || t.map lower == w!"if.") then
        some (sp + 1 + off, core, after, sp + inner.length + 2)
      else none
    | _ => none
  | _ => none

/-- The mark of an item, `\item[(i)]`, `\item[(a)]`, `\item[b)]`, `\item[2.]`, `\item[\textbf{(c)}]`:
the number of characters through its `]`. A mark is a label of at most six letters, digits and
`().-*` without a space; it is layout, not a word of the text (`\item[Step 1.]` is a heading,
`itemTitle`, and `\item[Or]` a word of the text, `joinsItems`). -/
def itemMark (rest : Codes) : Option Nat :=
  let (r, sp) := spaces rest
  match r with
  | 91 :: r1 =>
    let (inner, r2) := takeWhile (· != 93) r1
    match r2 with
    | 93 :: _ =>
      let core := (inner.reverse.dropWhile isSpace).reverse.dropWhile isSpace
      let fonts := [w!"\\textbf{", w!"\\textit{", w!"\\emph{", w!"\\textrm{", w!"\\upshape{", w!"\\textup{"]
      let core := match fonts.find? (·.isPrefixOf core) with
        | some fo => if core.getLast? == some 125 then (core.drop fo.length).dropLast else core
        | none => core
      let markChar (c : Nat) : Bool := isLetter c || isDigit c || [40, 41, 46, 45, 42].contains c
      if !core.isEmpty && core.length ≤ 6 && core.all markChar && !joinsItems core then some (sp + inner.length + 2) else none
    | _ => none
  | _ => none

/-- The value of a conditional of the article (`\newif\ifmarked`), kept with the macros
under its name. -/
def wIfTrue : Codes := w!"\\@iftrue"
def wIfFalse : Codes := w!"\\@iffalse"

/-- The names of TeX's conditionals and of the article's own (`\newif`), which nest. -/
def isCond (macros : Macros) (name : Codes) : Bool :=
  [w!"ifdefined", w!"ifx", w!"ifnum", w!"ifdim", w!"ifmmode", w!"iftrue", w!"iffalse", w!"ifodd"].contains name ||
  (match macros.lookup name with | some b => b == wIfTrue || b == wIfFalse | none => false)

/-- The two branches of a conditional, from just after its test: `A\else B\fi` gives
`A`, `B`, the offset of `B`, the text after `\fi` and the number of characters
through `\fi`. Conditionals inside are kept whole. -/
def condSplit (macros : Macros) : Codes → Nat → Bool → Codes → Codes → Nat → Nat →
    Option (Codes × Codes × Nat × Codes × Nat)
  | [], _, _, _, _, _, _ => none
  | [_], _, _, _, _, _, _ => none
  | c :: d :: cs, depth, inElse, th, el, k, elOff =>
    let push (x : Codes) (th el : Codes) : Codes × Codes :=
      if inElse then (th, x.reverse ++ el) else (x.reverse ++ th, el)
    if c == 92 && !isLetter d then
      -- a control symbol (`\\`, `\{`)
      let (th, el) := push [c, d] th el
      condSplit macros cs depth inElse th el (k + 2) elOff
    else if c == 92 then
      let (name, rest) := takeWhile isLetter (d :: cs)
      if depth == 0 && name == w!"fi" then
        -- (the branch after `\\else` begins with the letters `else`)
        some (th.reverse, if inElse then el.reverse.drop 4 else [], elOff, rest, k + 3)
      else if depth == 0 && name == w!"else" && !inElse then
        condSplit macros (d :: cs) depth true th el (k + 1) (k + 5)
      else
        let depth := if name == w!"fi" then depth - 1 else if isCond macros name then depth + 1 else depth
        let (th, el) := push [c] th el
        condSplit macros (d :: cs) depth inElse th el (k + 1) elOff
    else
      let (th, el) := push [c] th el
      condSplit macros (d :: cs) depth inElse th el (k + 1) elOff

/-- Does `pat` occur in the code points? -/
def hasInfix (pat : Codes) : Codes → Bool
  | [] => pat.isEmpty
  | c :: cs => (c :: cs).take pat.length == pat || hasInfix pat cs

/-- The drawing environment that a macro body opens and does not close
(`\def\bpic{\begin{tikzpicture}}`). -/
def opensSkip (body : Codes) : Option Codes :=
  wSkipEnvs.find? fun e => hasInfix (w!"\\begin{" ++ e ++ [125]) body && !hasInfix (w!"\\end{" ++ e ++ [125]) body

/-- The text after the end of the drawing environment `e`: after `\end{e}`, or after a
macro whose body ends it (`\def\epic{\end{tikzpicture}}`); with the number of code
points skipped. -/
def skipToEnd (macros : Macros) (e : Codes) : Nat → Codes → Nat → Option (Codes × Nat)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | g + 1, c :: cs, k =>
    let close := w!"\\end{" ++ e ++ [125]
    if c == 92 && (c :: cs).take close.length == close then some ((c :: cs).drop close.length, k + close.length)
    else if c == 92 then
      let m := takeWhile isLetter cs |>.1
      if !m.isEmpty && (match macros.lookup m with | some b => hasInfix close b | none => false) then
        some (cs.drop m.length, k + 1 + m.length)
      else skipToEnd macros e g cs (k + 1)
    else skipToEnd macros e g cs (k + 1)

/-- The argument of a drawing command, skipped: of `\xymatrix`, its options (`@C=2pc`) and
its braced group; of `\tikz`, its options and its braced group, or the path up to `;`.
The text after it and the number of code points. -/
def drawingArg (tikz : Bool) (rest : Codes) : Option (Codes × Nat) :=
  let (r0, n0) := if tikz then optArg ((spaces rest).1) else (rest, 0)
  let n0 := n0 + (if tikz then (spaces rest).2 else 0)
  let pre := takeWhile (· != 123) r0 |>.1
  let braced (r : Codes) (m : Nat) : Option (Codes × Nat) := match r with
    | 123 :: r1 => (group 100000 0 r1 []).map fun (_, r2, k) => (r2, m + 1 + k)
    | _ => none
  if tikz then
    match (spaces r0).1 with
    | 123 :: _ => braced (spaces r0).1 (n0 + (spaces r0).2)
    | _ =>
      let path := takeWhile (· != 59) r0 |>.1
      if path.length < r0.length && (path.filter (· == 36)).length % 2 == 0 then some (r0.drop (path.length + 1), n0 + path.length + 1)
      else none
  else if pre.length ≤ 60 && !pre.contains 36 && !pre.contains 10 && pre.all (· != 92) then
    braced (r0.drop pre.length) pre.length
  else none

/-- `\middle|`, `\middle\vert`: the text after the bar, and the length of what is before it. -/
def middleBar (rest : Codes) : Option (Codes × Nat) :=
  let (rest, k) := spaces rest
  match rest with
  | 124 :: r => some (r, k + 1)
  | 92 :: 118 :: 101 :: 114 :: 116 :: r => if r.head?.any isLetter then none else some (r, k + 5)
  | _ => none

/-- Lexer state: the remaining input, its offset and the mode stack (`true` entries
are math modes opened by `$`, `false` by other delimiters). -/
def lexAux (macros : Macros) : Nat → Codes → Nat → List Bool → List PTok →
    Option (List PTok × List Bool)
  | 0, _, _, _, _ => none
  | _ + 1, [], _, st, out => some (out.reverse, st)
  | f + 1, c :: cs, pos, st, out =>
    let math := !st.isEmpty
    let emit (t : Tok) (rest : Codes) (n : Nat) (st' : List Bool) :=
      lexAux macros f rest (pos + n) st' (⟨t, pos, math⟩ :: out)
    -- comments
    if c == 37 then
      let (_, rest) := takeWhile (· != 10) cs
      lexAux macros f (rest.drop 1) (pos + 1 + (cs.length - rest.length) + (if rest.isEmpty then 0 else 1)) st out
    else if isSpace c then
      -- a blank line in text mode is a paragraph break
      if c == 10 && !math then
        let (rest, n) := spaces cs
        let blank := (cs.take n).any (· == 10)
        if blank then lexAux macros f rest (pos + 1 + n) st (⟨.par, pos, false⟩ :: out)
        else lexAux macros f rest (pos + 1 + n) st out
      else lexAux macros f cs (pos + 1) st out
    else if c == 36 then
      match st, cs with
      | true :: st', _ => lexAux macros f cs (pos + 1) st' (⟨.mclose, pos, true⟩ :: out)
      -- `$$…$$` is a display, like `\[…\]`
      | [], 36 :: ds =>
        lexAux macros f ds (pos + 2) [false] (⟨.begin w!"displaymath", pos, false⟩ :: out)
      | false :: st', 36 :: ds =>
        lexAux macros f ds (pos + 2) st' (⟨.finish w!"displaymath", pos, true⟩ :: out)
      | _, _ => lexAux macros f cs (pos + 1) (true :: st) (⟨.mopen, pos, true⟩ :: out)
    else if c == 92 then
      match cs with
      | [] => none
      | d :: ds =>
        if !isLetter d then
          -- control symbols
          if [40, 41, 91, 93].contains d && (macros.lookup [d]).isSome then
            emit (.csym d) ds 2 st
          else if d == 40 then lexAux macros f ds (pos + 2) (false :: st) (⟨.mopen, pos, true⟩ :: out)
          else if d == 91 then
            lexAux macros f ds (pos + 2) (false :: st) (⟨.begin w!"displaymath", pos, math⟩ :: out)
          else if d == 41 then
            match st with
            | false :: st' => lexAux macros f ds (pos + 2) st' (⟨.mclose, pos, true⟩ :: out)
            | _ => none
          else if d == 93 then
            match st with
            | false :: st' => lexAux macros f ds (pos + 2) st' (⟨.finish w!"displaymath", pos, true⟩ :: out)
            | _ => none
          else if d == 44 || d == 33 || d == 59 || d == 58 || d == 32 || d == 10 then
            lexAux macros f ds (pos + 2) st out
          else if d == 92 then
            let (rest, n) := optArg ds
            emit (.csym 92) rest (2 + n) st
          else emit (.csym d) ds 2 st
        else
          let (name0, rest0) := takeWhile isLetter cs
          let (name, rest) := match rest0 with
            | 42 :: r => if name0 == w!"section" then (name0 ++ [42], r) else (name0, rest0)
            | _ => (name0, rest0)
          let n := name.length + 1
          -- (`\iffalse … \fi` is text that is not printed, `\iftrue … \else … \fi` the text
          -- before `\else`: conditionals whose value is fixed, as those of the article)
          let known : Option Codes :=
            if name == w!"iffalse" then some wIfFalse else if name == w!"iftrue" then some wIfTrue
            else if !math && wEndMarks.contains name then none else macros.lookup name
          match known with
          | some body0 =>
            -- a conditional of the article (`\newif`): the branch that its value selects
            if body0 == wIfTrue || body0 == wIfFalse then
              match condSplit macros rest 0 false [] [] 0 0 with
              | some (th, el, elOff, after, k) =>
                let (br, off) := if body0 == wIfTrue then (th, 0) else (el, elOff)
                match lexAux macros f br (pos + n + off) st [] with
                | some (ts, st') => lexAux macros f after (pos + n + k) st' (ts.reverse ++ out)
                | none => none
              | none => emit (.cmd name) rest n st
            else
            let (body, rest, k) := expand macros name body0 rest
            -- (the body without the macro itself: `\let\old\longmapsto` and then
            -- `\renewcommand{\longmapsto}{…\old…}` uses the original `\longmapsto`)
            match lexAux (macros.filter (·.1 != name)) f body pos st [] with
            -- (a macro may open or close a formula: `\newcommand{\be}{\begin{equation}}`)
            -- (the tokens of the body lie within the call: a long body, or one whose argument
            -- is moved back in it, must not place them after what follows the call)
            | some (ts, st') =>
              let last := pos + n + k - 1
              lexAux macros f rest (pos + n + k) st'
                ((ts.map fun t => if t.pos > last then { t with pos := last } else t).reverse ++ out)
            -- a body the lexer cannot read (layout code with `\makeatletter` internals) is an
            -- unknown command; one that opens a drawing (`\def\bpic{\begin{tikzpicture}}`) skips
            -- the drawing, to its end or to a macro that ends it
            | none =>
              match opensSkip body with
              | some e =>
                match skipToEnd macros e (rest.length + 1) rest 0 with
                | some (r', k') => lexAux macros f r' (pos + n + k + k') st out
                | none => lexAux macros f rest (pos + n + k) st (⟨.cmd name, pos, math⟩ :: out)
              | none => lexAux macros f rest (pos + n + k) st (⟨.cmd name, pos, math⟩ :: out)
          | none =>
          -- `\noindent\textbf{Proof.} …`: a proof that has no environment (`Segment.go`)
          match (if !math && wTitleFonts.contains name && (atHeading 4 out || out.head?.any (·.tok == .punct 46)) then proofHeading false (c :: cs) else none) with
          | some (off, title, after, k) =>
            let mark : List PTok := if name == w!"paragraph" || name == w!"subparagraph" then [⟨.cmd name, pos, false⟩]
              else if afterPar out && paraHeading rest then [⟨.cmd w!"@paraheading", pos, false⟩] else []
            match lexAux macros f title (pos + off) [] (mark ++ [⟨.begin w!"@proofhand", pos, false⟩]) with
            | some (ts, []) => lexAux macros f after (pos + k) st (⟨.finish w!"@proofhand", pos + k - 1, false⟩ :: ts.reverse ++ out)
            | _ => none
          | none =>
          if name == w!"begin" || name == w!"end" then
            match rest with
            | 123 :: r =>
              let (env0, r') := takeWhile (· != 125) r
              let len := n + env0.length + 2
              let env := envAlias macros env0
              -- An unresolved command could change the math/text boundary.
              if env0.head? == some 92 && env == env0 then none else
              let isDisplay := wDisplayEnvs.contains env
              -- drawings and verbatim text are not prose: skipped to their end
              if name == w!"begin" && wSkipEnvs.contains env0 then
                let close := w!"\\end{" ++ env0 ++ w!"}"
                let rec find : Nat → Codes → Nat → Option (Codes × Nat)
                  | 0, _, _ => none
                  | _ + 1, [], _ => none
                  | g + 1, d :: ds, k =>
                    if (d :: ds).take close.length == close then some ((d :: ds).drop close.length, k + close.length)
                    else find g ds (k + 1)
                match find (r'.length + 1) (r'.drop 1) 0 with
                | some (r'', k) => lexAux macros f r'' (pos + len + k) st out
                | none => none
              else
              if name == w!"begin" then
                -- the options of a list environment are layout
                let (r'', k) := if wListEnvs.contains env then optArg (r'.drop 1) else (r'.drop 1, 0)
                emit (.begin env) r'' (len + k) (if isDisplay then false :: st else st)
              else
                let st' := if isDisplay then st.drop 1 else st
                lexAux macros f (r'.drop 1) (pos + len) st' (⟨.finish env, pos, math⟩ :: out)
            | _ => none
          else if name == w!"label" || name == w!"ref" || name == w!"eqref" || name == w!"cite"
              || name == w!"citep" || name == w!"citet" || wSelfRefs.contains name then
            -- (`\ref*{l}`, `\cref*{l}`: the starred forms print the same reference)
            let (rest, nStar) := match rest with
              | 42 :: r => (r, 1)
              | _ => (rest, 0)
            let (r1, n1) := optArg rest
            -- (spaces and a line break may stand before the braces: `\cite[Lemma~2]` at the
            -- end of a line, `{key}` on the next)
            let sp := (r1.takeWhile fun c => c == 32 || c == 10 || c == 9).length
            let (r1, n1) := (r1.drop sp, n1 + nStar + sp)
            match r1 with
            | 123 :: r =>
              let (arg, r') := takeWhile (· != 125) r
              -- `\cref{l}` prints its own noun (`Lemma 2.1`): it cites like `\eqref{l}`
              let kind := if name == w!"label" then RefKind.label else if name == w!"ref" then .ref
                else if name == w!"eqref" || wSelfRefs.contains name then .eqref else .cite
              emit (.ref kind arg) (r'.drop 1) (n + n1 + arg.length + 2) st
            -- (`\label` as a name in drawing code: `\foreach \x/\label in …`)
            | _ => emit (.cmd name) rest n st
          -- `\paragraph{Case 1.}` in a proof: the heading of a case, as `\textbf{Case 1.}` at the beginning of a paragraph
          else if !math && (name == w!"paragraph" || name == w!"subparagraph") && (caseTitle rest).isSome then
            match caseTitle rest with
            | some (r, k) => lexAux macros f r (pos + n + k) st (⟨.cmd w!"@paraheading", pos, math⟩ :: ⟨.par, pos, math⟩ :: out)
            | none => none
          else if wSkipArgs.contains name then
            -- (`\subsection*{…}`)
            let (rest, n) := if wSections.contains name && rest.head? == some 42 then (rest.drop 1, n + 1) else (rest, n)
            -- skip an optional argument and all directly following braced groups
            let rec skip : Nat → Codes → Nat → Option (Codes × Nat)
              | 0, r, k => some (r, k)
              | g + 1, r, k =>
                let (r1, n1) := optArg r
                match r1 with
                | 123 :: r2 =>
                  match group 100000 0 r2 [] with
                  | some (_, r3, n3) => skip g r3 (k + n1 + 1 + n3)
                  | none => none
                | _ => some (r1, k + n1)
            -- `\subsection{Proof of Theorem~\ref{l}}`: a proof of the result `l`
            -- (`\subsection*{Proof}`: of the result before it)
            let proofOf : Option (Option Codes) :=
              if wSections.contains name then
                match (optArg rest).1 with
                | 123 :: r => match group 100000 0 r [] with
                  | some (title, _, _) => match proofOfTitle title with
                    | some l => some (some l)
                    | none => if nameWords title false [] [] == [w!"proof"] then some none else none
                  | none => none
                | _ => none
              else none
            match skip 4 rest 0, proofOf with
            | some (r, k), some l =>
              let named : List PTok := match l with | some l => [⟨.ref .ref l, pos, math⟩] | none => []
              lexAux macros f r (pos + n + k) st
                (named ++ ⟨.begin w!"@proofsec", pos, math⟩ :: ⟨.cmd name, pos, math⟩ :: out)
            | some (r, k), none =>
              -- an equation tag is layout
              if name == w!"tag" then lexAux macros f r (pos + n + k) st out
              else emit (.cmd name) r (n + k) st
            | none, _ => none
          -- (the marks of a heading that are no text fonts, `\underline{Case 2.}`)
          else if !math && (name == w!"underline" || name == w!"textsc" || name == w!"textsl" || name == w!"textsf") && afterPar out &&
              (paraHeading rest || formulaHeading rest) then
            emit (.cmd w!"@paraheading") rest n st
          -- a diagram of `xy` (`\xymatrix@C=2pc{A\ar[r]&B}`) and a drawing of TikZ (`\tikz[…]{…}`,
          -- `\tikz \draw …;`) are not text: skipped
          else if name == w!"xymatrix" || name == w!"tikz" then
            match drawingArg (name == w!"tikz") rest with
            | some (r', k') => lexAux macros f r' (pos + n + k') st out
            | none => emit (.cmd name) rest n st
          else if whiteColor name rest then emit (.cmd w!"@white") rest n st
          else if wDropArg.contains name then
            -- colour and margin notes are layout: the command with its argument
            let (r1, n1) := optArg rest
            match r1 with
            | 123 :: r2 =>
              match group 100000 0 r2 [] with
              | some (_, r3, n3) => lexAux macros f r3 (pos + n + n1 + 1 + n3) st out
              | none => none
            | _ => lexAux macros f r1 (pos + n + n1) st out
          else if !math && wDropText.contains name then
            -- `\item \emph{$A\ge z$ and $B\le1+z$.}`: the heading of a case, not a claim
            if afterItem out && (name == w!"emph" || name == w!"textit" || name == w!"textbf") then
              -- (after `\item\label{…}`: the heading first, so that the sentence begins with it)
              match out with
              | l@⟨.ref .label _, _, _⟩ :: r => lexAux macros f rest (pos + n) st (l :: ⟨.cmd w!"@heading", pos, math⟩ :: r)
              | _ => emit (.cmd w!"@heading") rest n st
            -- `\emph{Signed coefficients.}` at the start of a paragraph of a proof: the
            -- heading of the paragraph, words that end with a period
            -- (and `\emph{$x\ge0$.}`)
            else if afterPar out && (name == w!"emph" || name == w!"textit" || name == w!"textbf") &&
                (paraHeading rest || formulaHeading rest) then
              emit (.cmd w!"@paraheading") rest n st
            else lexAux macros f rest (pos + n) st out
          else if math && wDropMath.contains name then
            -- (`\left\{x\in A\,\middle|\,x>0\right\}`: the bar between the parts, `\mid`)
            match (if name == w!"middle" then middleBar rest else none) with
            | some (r, k) => emit (.cmd w!"mid") r (n + k) st
            | none => lexAux macros f rest (pos + n) st out
          else if math && (name == w!"text" || name == w!"textup" || name == w!"textrm" ||
              name == w!"mbox" || name == w!"hbox" || name == w!"textnormal") then
            -- `\text{for every integer }`: words, as in the running text; `\text{for all $x\in A$}`: its words
            -- and its formulas (anything else keeps the letters)
            match rest with
            | 123 :: r =>
              match group 100000 0 r [] with
              | some (inner, r', k) =>
                match lexAux macros f inner (pos + n + 1) [] [] with
                | some (ts, []) =>
                  -- (`\text{ }`: a space)
                  if ts.isEmpty then lexAux macros f r' (pos + n + 1 + k) st out else
                  if ts.all (fun p => match p.tok with | .word _ | .punct _ => true | _ => false) then
                    lexAux macros f r' (pos + n + 1 + k) st
                      (⟨.rbrace, pos + n + k, true⟩ :: (ts.reverse.map fun p => { p with math := true }) ++
                        ⟨.lbrace, pos + n, true⟩ :: ⟨.cmd w!"text", pos, true⟩ :: out)
                  else (match (if ts.any (·.tok == .mopen) then textGroups (ts.length + 1) ts else none) with
                    | some gs => lexAux macros f r' (pos + n + 1 + k) st (gs.reverse ++ out)
                    | none => emit (.cmd name) rest n st)
                | _ => emit (.cmd name) rest n st
              | none => emit (.cmd name) rest n st
            | _ => emit (.cmd name) rest n st
          else if math then
            -- `\vcentcolon=` is `:=`
            if name == w!"vcentcolon" && rest.head? == some 61 then
              emit (.cmd w!"coloneqq") (rest.drop 1) (n + 1) st
            -- `\smash{x}`, `\smash[b]{x}`, `\ensuremath{x}`: the group; `\mathrlap{x}`, `\mathllap{x}`,
            -- `\mathclap{x}` (`\rlap`, `\llap`, `\clap`): the group too, typeset without its width
            else if name == w!"smash" || name == w!"ensuremath" || name == w!"mathrlap" || name == w!"mathllap" ||
                name == w!"mathclap" || name == w!"rlap" || name == w!"llap" || name == w!"clap" then
              let (r1, n1) := optArg rest
              lexAux macros f r1 (pos + n + n1) st out
            -- `\raisebox{.15\baselineskip}{x}`: the second group
            else if name == w!"raisebox" then
              match rest with
              | 123 :: r =>
                match group 100000 0 r [] with
                | some (_, r', k) =>
                  let (r2, n2) := optArg r'
                  let (r3, n3) := optArg r2
                  lexAux macros f r3 (pos + n + 1 + k + n2 + n3) st out
                | none => none
              | _ => lexAux macros f rest (pos + n) st out
            -- `\phantom{x}`, `\vphantom{x}`: nothing (space of the size of `x`)
            else if name == w!"phantom" || name == w!"vphantom" || name == w!"hphantom" then
              match rest with
              | 123 :: r =>
                match group 100000 0 r [] with
                | some (_, r', k) => lexAux macros f r' (pos + n + 1 + k) st out
                | none => none
              | _ => lexAux macros f rest (pos + n) st out
            -- `\mkern-2mu`, `\kern1pt`: a space, with its dimension
            else if name == w!"mkern" || name == w!"kern" || name == w!"mskip" || name == w!"hskip" then
              let (r1, k1) := dimen rest
              lexAux macros f r1 (pos + n + k1) st out
            -- `\cal M`, `{\cal M}`, `\bf x`, `\Bbb R`: the old font switches, as `\mathcal{M}`
            else if (oldFont name).isSome then
              let font := (oldFont name).getD name
              let r := rest.dropWhile (· == 32)
              let sp := rest.length - r.length
              match r with
              | c :: r' =>
                if isLetter c then
                  lexAux macros f r' (pos + n + sp + 1) st
                    (⟨.rbrace, pos, math⟩ :: ⟨.mvar c, pos, math⟩ :: ⟨.lbrace, pos, math⟩ :: ⟨.cmd font, pos, math⟩ :: out)
                else emit (.cmd font) rest n st
              | [] => emit (.cmd font) rest n st
            -- `\not\in`, `\not=`: `\notin`, `\neq`
            else if name == w!"not" then
              let r := rest.dropWhile (· == 32)
              let sp := rest.length - r.length
              if r.take 3 == w!"\\in" && !((r.drop 3).head?.any isLetter) then emit (.cmd w!"notin") (r.drop 3) (n + sp + 3) st
              else if r.head? == some 61 then emit (.cmd w!"neq") (r.drop 1) (n + sp + 1) st
              else emit (.cmd name) rest n st
            -- `\mathrel{:=}`, as many articles define `\defeq`
            else if name == w!"mathrel" && rest.take 4 == w!"{:=}" then
              emit (.cmd w!"coloneqq") (rest.drop 4) (n + 4) st
            else
            match mathAlias name with
            | some t => emit t rest n st
            | none => emit (.cmd name) rest n st
          -- `\item[\emph{Monotonicity.}]`, `\item[Step 1.]`: the heading of the item, as
          -- `\item \emph{Monotonicity.}` is
          else if name == w!"item" then
            match itemTitle rest with
            | some (off, title, after, k) =>
              match lexAux macros f title (pos + n + off) [] [] with
              | some (ts, []) =>
                lexAux macros f after (pos + n + k) st
                  (ts.reverse ++ ⟨.cmd w!"@heading", pos + n, false⟩ :: ⟨.cmd name, pos, false⟩ :: out)
              | _ => emit (.cmd name) rest n st
            | none =>
              -- `\item[(i)]`, `\item[(a)]`, `\item[2.]`: the mark of the item is layout
              match itemMark rest with
              | some k => emit (.cmd name) (rest.drop k) (n + k) st
              | none => emit (.cmd name) rest n st
          else emit (.cmd name) rest n st
    else if c == 123 then
      if math then emit .lbrace cs 1 st else
      -- (`{\bf Proof.} …`)
      match (if atHeading 4 out || out.head?.any (·.tok == .punct 46) then proofHeading false (c :: cs) else none) with
      | some (off, title, after, k) =>
        match lexAux macros f title (pos + off) [] [⟨.begin w!"@proofhand", pos, false⟩] with
        | some (ts, []) => lexAux macros f after (pos + k) st (⟨.finish w!"@proofhand", pos + k - 1, false⟩ :: ts.reverse ++ out)
        | _ => none
      | none => lexAux macros f cs (pos + 1) st out
    else if c == 125 then
      if math then emit .rbrace cs 1 st else lexAux macros f cs (pos + 1) st out
    else if math then
      if isLetter c then emit (.mvar c) cs 1 st
      -- digits are separate tokens, as in TeX (`\frac14`); the grammar groups numerals
      else if isDigit c then emit (.mnum (c - 48)) cs 1 st
      -- `:=` defines, as `\coloneqq` does
      else if c == 58 && cs.head? == some 61 then emit (.cmd w!"coloneqq") (cs.drop 1) 2 st
      else emit (.msym c) cs 1 st
    else if isWordChar c then
      -- (`Proof. …`, `Sketch of proof. …` at the beginning of a paragraph)
      match (if (c == 80 || c == 83) && atHeading 4 out then proofHeading true (c :: cs) else none) with
      | some (off, title, after, k) =>
        match lexAux macros f title (pos + off) [] [⟨.begin w!"@proofhand", pos, false⟩] with
        | some (ts, []) => lexAux macros f after (pos + k) st (⟨.finish w!"@proofhand", pos + k - 1, false⟩ :: ts.reverse ++ out)
        | _ => none
      | none =>
      let (w, rest, n) := accentedWord (cs.length + 2) (c :: cs) [] 0
      emit (.word w) rest n st
    else emit (.punct c) cs 1 st

/-! ### Macros

The preamble's macros are expanded where they are used: `\newcommand`,
`\renewcommand` and `\providecommand` (starred or not, with or without braces
around the name), with up to nine arguments and an optional first argument,
`\def` with undelimited arguments, `\DeclareMathOperator` (an operator name) and
`\let`. A macro with arguments is kept with its body prefixed by `#n` (a
parameterless body never starts with `#`), and the default of an optional first
argument under the name followed by `#`. -/

/-- A control sequence name after optional spaces: `\name`, `{\name}`, or a
control symbol. -/
def csName (cs : Codes) : Option (Codes × Codes) :=
  match (spaces cs).1 with
  | 123 :: r =>
    match (spaces r).1 with
    | 92 :: r =>
      let (m, r') := takeWhile isLetter r
      let (m, r') := if m.isEmpty then (r.take 1, r.drop 1) else (m, r')
      match (spaces r').1 with
      | 125 :: r'' => some (m, r'')
      | _ => none
    | _ => none
  | 92 :: r =>
    let (m, r') := takeWhile isLetter r
    if m.isEmpty then some (r.take 1, r.drop 1) else some (m, r')
  | _ => none

/-- The arity marker of a macro body, `#n`. -/
def arityMark (n : Nat) : Codes := if n == 0 then [] else [35, 48 + n]

/-- `[n]` and `[default]` of a `\newcommand`, then the braced body: the body with
its arity marker, the default of an optional first argument, and the rest. -/
def macroDef (r : Codes) : Option (Codes × Option Codes × Codes) :=
  let r := (spaces r).1
  let (n, r) := match r with
    | 91 :: d :: 93 :: r => if isDigit d then (d - 48, r) else (0, 91 :: d :: 93 :: r)
    | r => (0, r)
  let r := (spaces r).1
  let (dflt, r) := match n, r with
    | _ + 1, 91 :: r => let (a, b) := takeWhile (· != 93) r; (some a, b.drop 1)
    | _, r => (none, r)
  match (spaces r).1 with
  | 123 :: body =>
    match group 100000 0 body [] with
    | some (b, r', _) => some (arityMark n ++ b, dflt, r')
    | none => none
  | _ => none

/-- The parameters of a `\def`: `#1#2…` up to the body; `none` for delimited parameters. -/
def defParams : Codes → Nat → Option (Nat × Codes)
  | 123 :: r, n => some (n, 123 :: r)
  -- (`\def\bR {\mathbb{R}}`: a space before the body)
  | 32 :: r, n => defParams r n
  | 35 :: d :: r, n => if d == 49 + n then defParams r (n + 1) else none
  | _, _ => none

/-- Add a definition; a later definition of the same name replaces the earlier one. -/
def define (m b : Codes) (acc : Macros) : Macros :=
  -- A conflicting preamble definition disqualifies a display alias. The
  -- sentinel cannot be a control word. Ordinary macro lookup is unchanged.
  let marked := if (acc.lookup m).any (· != b) && (acc.lookup (0 :: m)).isNone
    then (0 :: m, []) :: acc else acc
  (m, b) :: marked.filter (·.1 != m)

/-- The macros and theorem environments of a preamble. -/
def macrosAux : Nat → Codes → Macros → Option Macros
  | 0, _, _ => none
  | _ + 1, [], acc => some acc.reverse
  | f + 1, c :: cs, acc =>
    if c == 92 then
      let (name, rest) := takeWhile isLetter cs
      if name == w!"newtheorem" then
        -- `\newtheorem{env}[counter]{Printed}[within]`, `\newtheorem*{env}{Printed}`
        let r := (spaces (match rest with | 42 :: r => r | r => r)).1
        match r with
        | 123 :: r =>
          let (env, r1) := takeWhile (· != 125) r
          let (r2, _) := optArg (spaces (r1.drop 1)).1
          match (spaces r2).1 with
          | 123 :: r3 =>
            match group 100000 0 r3 [] with
            | some (printed, r4, _) =>
              match kindOf printed with
              | some k => macrosAux f r4 ((123 :: env, k) :: acc)
              | none => macrosAux f r4 acc
            | none => macrosAux f r3 acc
          | r2 => macrosAux f r2 acc
        | r => macrosAux f r acc
      else if name == w!"declaretheorem" then
        -- `\declaretheorem[name=Printed, …]{env}`, `\declaretheorem{theorem}`
        let (opts, r) := match rest with
          | 91 :: r => let (a, b) := takeWhile (· != 93) r; (a, b.drop 1)
          | r => ([], r)
        match (spaces r).1 with
        | 123 :: r =>
          let (env, r1) := takeWhile (· != 125) r
          match kindOf opts <|> kindOf env with
          | some k => macrosAux f (r1.drop 1) ((123 :: env, k) :: acc)
          | none => macrosAux f (r1.drop 1) acc
        | r => macrosAux f r acc
      else if name == w!"newcommand" || name == w!"renewcommand" || name == w!"providecommand" then
        let r := match rest with | 42 :: r => r | r => r
        match csName r with
        | some (m, r') =>
          match macroDef r' with
          | some (b, dflt, r'') =>
            if name == w!"providecommand" && acc.any (·.1 == m) then macrosAux f r'' acc
            else
              let acc := (define m b acc).filter (·.1 != m ++ [35])
              let acc := match dflt with | some d => (m ++ [35], d) :: acc | none => acc
              macrosAux f r'' acc
          | none => macrosAux f r' acc
        | none => macrosAux f rest acc
      else if name == w!"newif" then
        -- `\newif\ifmarked`: a conditional, false until `\markedtrue`
        match csName rest with
        | some (m, r') => if m.take 2 == w!"if" then macrosAux f r' (define m wIfFalse acc) else macrosAux f r' acc
        | none => macrosAux f rest acc
      else if name == w!"ifdefined" || name == w!"iffalse" || name == w!"iftrue" || (match acc.lookup name with
          | some b => b == wIfTrue || b == wIfFalse | none => false) then
        -- `\ifdefined\cleanversion\markedfalse\else\markedtrue\fi`: the branch taken
        -- (`\iffalse … \fi`: macros that are not defined)
        let (val, r') : Bool × Codes :=
          if name == w!"iffalse" || name == w!"iftrue" then (name == w!"iftrue", rest)
          else if name == w!"ifdefined" then
            match csName rest with
            | some (t, r') => (acc.any (·.1 == t), r')
            | none => (false, rest)
          else (acc.lookup name == some wIfTrue, rest)
        match condSplit acc r' 0 false [] [] 0 0 with
        | some (th, el, _, after, _) => macrosAux f ((if val then th else el) ++ [32] ++ after) acc
        | none => macrosAux f r' acc
      else if (name.length > 4 && name.drop (name.length - 4) == w!"true" &&
            isCond acc (w!"if" ++ name.take (name.length - 4)) ) then
        macrosAux f rest (define (w!"if" ++ name.take (name.length - 4)) wIfTrue acc)
      else if (name.length > 5 && name.drop (name.length - 5) == w!"false" &&
            isCond acc (w!"if" ++ name.take (name.length - 5))) then
        macrosAux f rest (define (w!"if" ++ name.take (name.length - 5)) wIfFalse acc)
      else if name == w!"def" then
        match csName rest with
        | some (m, r') =>
          match defParams r' 0 with
          | some (n, 123 :: body) =>
            match group 100000 0 body [] with
            | some (b, r'', _) => macrosAux f r'' (define m (arityMark n ++ b) acc)
            | none => macrosAux f r' acc
          | _ => macrosAux f r' acc
        | none => macrosAux f rest acc
      else if name == w!"DeclarePairedDelimiter" then
        -- `\DeclarePairedDelimiter{\abs}{\lvert}{\rvert}` (mathtools): `\abs{x}` is
        -- `\lvert x\rvert`
        match csName rest with
        | some (m, r') =>
          match (spaces r').1 with
          | 123 :: b1 =>
            match group 100000 0 b1 [] with
            | some (l, r1, _) =>
              match (spaces r1).1 with
              | 123 :: b2 =>
                match group 100000 0 b2 [] with
                | some (rt, r2, _) =>
                  let acc := (define m (arityMark 2 ++ l ++ [32, 35, 50, 32] ++ rt) acc).filter (·.1 != m ++ [35])
                  macrosAux f r2 ((m ++ [35], [42]) :: acc)
                | none => macrosAux f r' acc
              | _ => macrosAux f r' acc
            | none => macrosAux f r' acc
          | _ => macrosAux f r' acc
        | none => macrosAux f rest acc
      else if name == w!"DeclareMathOperator" then
        let r := match rest with | 42 :: r => r | r => r
        match csName r with
        | some (m, r') =>
          match (spaces r').1 with
          | 123 :: body =>
            match group 100000 0 body [] with
            | some (b, r'', _) => macrosAux f r'' (define m (w!"\\operatorname{" ++ b ++ [125]) acc)
            | none => macrosAux f r' acc
          | _ => macrosAux f r' acc
        | none => macrosAux f rest acc
      else if name == w!"let" then
        match csName rest with
        | some (m, r') =>
          let r' := match (spaces r').1 with | 61 :: r => r | r => r
          match csName r' with
          | some (t, r'') =>
            -- `\let\a\b` makes `\a` the current meaning of `\b`
            let b := match acc.lookup t with | some b => b | none => 92 :: t
            if t.all isLetter || t.length == 1 then macrosAux f r'' (define m b acc) else macrosAux f r'' acc
          | none => macrosAux f r' acc
        | none => macrosAux f rest acc
      else macrosAux f rest acc
    else macrosAux f cs acc

end Lex

def macrosOf (preamble : Codes) : Option Macros := Lex.macrosAux (preamble.length + 1) preamble []

def lex (macros : Macros) (input : Codes) (offset : Nat := 0) : Option (List PTok) :=
  match Lex.lexAux macros (4 * input.length + 16) input offset [] [] with
  | some (ts, []) => some ts
  | _ => none

/-! ## Source and paragraph blocks

The source is the list of its lines, each a list of code points. Blank lines
separate paragraph blocks. Each block is lexed on its own, with positions
relative to the block's start, so that the lexing of a block depends only on
its text, the preamble macros and the math mode it starts in. -/

abbrev Source := List Codes

/-- The text of lines, each followed by a newline. -/
def joinLines (ls : List Codes) : Codes := (ls.map fun l => l ++ [10]).flatten

/-- Offset just after the given lines (each followed by a newline). -/
def linesOffset (ls : List Codes) : Nat := ls.foldl (fun a l => a + l.length + 1) 0

def blankLine (l : Codes) : Bool := l.all Lex.isSpace

/-- The environments that a line begins (`true`) and ends (`false`), in order: the
names in `\begin{…}` and `\end{…}`. The line is read once, and a name is looked at
only where a backslash stands: the kernel audit evaluates this on every line of an
article, and its memory grows with every step. -/
def envMarks : Codes → List (Bool × Codes)
  | [] => []
  | c :: cs =>
    if c == 92 then
      if cs.take 6 == w!"begin{" then
        let name := (cs.drop 6).takeWhile (· != 125)
        if ((cs.drop 6).drop name.length).head? == some 125 then (true, name) :: envMarks cs else envMarks cs
      else if cs.take 4 == w!"end{" then
        let name := (cs.drop 4).takeWhile (· != 125)
        if ((cs.drop 4).drop name.length).head? == some 125 then (false, name) :: envMarks cs else envMarks cs
      else envMarks cs
    else envMarks cs

/-- Do the lines open a drawing or verbatim environment that they do not close (a
blank line inside it does not end the block)? More `\begin{e}` than `\end{e}`, for one
of these environments `e`. -/
def openSkip (ls : List Codes) : Bool :=
  let ms := ls.flatMap envMarks
  Lex.wSkipEnvs.any fun e =>
    (ms.filter (· == (false, e))).length < (ms.filter (· == (true, e))).length

/-- The number of `\iffalse` that are open after a line, given those open before it: a
conditional inside one opens one more, and `\fi` closes one. A comment (`%`) ends the line. -/
def ifDepth : Nat → Codes → Nat → Nat
  | 0, _, d => d
  | _ + 1, [], d => d
  | f + 1, c :: cs, d =>
    if c == 37 then d
    else if c == 92 then
      let name := (Lex.takeWhile Lex.isLetter cs).1
      let d := if name == w!"iffalse" then d + 1
        else if d == 0 then d
        else if name == w!"fi" then d - 1
        else if Lex.isCond [] name then d + 1 else d
      ifDepth f (if name.isEmpty then cs.drop 1 else cs.drop name.length) d
    else ifDepth f cs d

/-- Do the lines open an `\iffalse` that they do not close (a blank line inside it does
not end the block)? -/
def openIf (ls : List Codes) : Bool := ls.foldl (fun d l => ifDepth (l.length + 1) l d) 0 > 0

/-- Group lines into paragraph blocks (start offset, lines); blank lines separate
blocks, except inside a drawing or verbatim environment and inside `\iffalse … \fi`. -/
def blocksOf : List Codes → Nat → Option (Nat × List Codes) → List (Nat × List Codes) → List (Nat × List Codes)
  | [], _, cur, acc => (cur.toList ++ acc).reverse
  | l :: ls, pos, cur, acc =>
    if blankLine l && !(cur.any fun (_, c) => openSkip c || openIf c) then blocksOf ls (pos + l.length + 1) none (cur.toList ++ acc)
    else match cur with
      | none => blocksOf ls (pos + l.length + 1) (some (pos, [l])) acc
      | some (p, c) => blocksOf ls (pos + l.length + 1) (some (p, c ++ [l])) acc

def isNotionsBegin (l : Codes) : Bool := (w!"\\begin{leanifynotions}").isPrefixOf (l.dropWhile Lex.isSpace)
def isNotionsEnd (l : Codes) : Bool := (w!"\\end{leanifynotions}").isPrefixOf (l.dropWhile Lex.isSpace)

/-- Environments inside a paragraph that are part of its text: displays and lists. -/
def notionInlineEnvs : List Codes := [w!"equation", w!"equation*", w!"align", w!"align*", w!"aligned", w!"alignat",
  w!"alignat*", w!"gather", w!"gather*", w!"gathered", w!"multline", w!"multline*", w!"split", w!"cases",
  w!"array", w!"matrix", w!"pmatrix", w!"bmatrix", w!"vmatrix", w!"subequations", w!"displaymath", w!"math",
  w!"enumerate", w!"itemize"]

def headingLine (l : Codes) : Bool :=
  let t := l.dropWhile Lex.isSpace
  [w!"\\section", w!"\\subsection", w!"\\subsubsection", w!"\\paragraph"].any fun h => h.isPrefixOf t

/-- The paragraphs of the notions block as definitions. A paragraph of plain text (outside
every environment but displays and lists, and no heading) is read as the statement of a
definition: `\begin{leanifynotion}` and `\end{leanifynotion}` are put around its lines
(the segmenter reads this environment as a `definition` in which a sentence that defines
nothing is commentary), so the block needs no environments. The line before the paragraph takes the place of the opening
one: the paragraph keeps its offsets. `d` is the number of other environments that are
open before the paragraph. -/
def wrapNotions : Nat → List (Nat × List Codes) → List (Nat × List Codes)
  | _, [] => []
  | d, (off, ls) :: rest =>
    let ms := (ls.flatMap envMarks).filter fun (_, e) => !notionInlineEnvs.contains e
    let d' := d + (ms.filter (·.1)).length - (ms.filter (!·.1)).length
    if d == 0 && ms.isEmpty && !ls.any headingLine then
      (off - 22, w!"\\begin{leanifynotion}" :: ls ++ [w!"\\end{leanifynotion}"]) :: wrapNotions d' rest
    else (off, ls) :: wrapNotions d' rest

/-- The paragraph blocks of the body of an article (its lines after `\begin{document}`,
which start at offset `off`), in the order in which they are read. That is the order of
the article, but for the lines between `\begin{leanifynotions}` and
`\end{leanifynotions}` (each on a line of its own): they are read first, wherever they
stand, so that an appendix can define the notions that the article uses from its first
page on, and their paragraphs of plain text are definitions (`wrapNotions`). Every block
keeps its offset in the source, so findings name the true place. -/
def bodyBlocks (ls : List Codes) (off : Nat) : List (Nat × List Codes) :=
  match ls.findIdx? isNotionsBegin with
  | none => blocksOf ls off none []
  | some i =>
    let after := ls.drop (i + 1)
    match after.findIdx? isNotionsEnd with
    | none => blocksOf ls off none []
    | some j =>
      let o1 := off + linesOffset (ls.take (i + 1))
      let o2 := o1 + linesOffset (after.take (j + 1))
      wrapNotions 0 (blocksOf (after.take j) o1 none []) ++ blocksOf (ls.take i) off none [] ++
        blocksOf (after.drop (j + 1)) o2 none []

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

/-- Lex one paragraph block (positions relative to its start), continuing the
math-mode stack. -/
def lexBlock (macros : Macros) (block : Codes) (st : List Bool) : Option (List PTok × List Bool) :=
  (Lex.lexAux macros (4 * block.length + 16) block 0 st []).map fun (ts, st) => (dropLoose none [] ts, st)

/-- The paragraph break after a block (none inside an open formula). -/
def blockBreak (st : List Bool) : List PTok := if st.isEmpty then [⟨.par, 0, false⟩] else []

/-- Shift token positions by a block's start offset. -/
def PTok.shift (base : Nat) (t : PTok) : PTok := { t with pos := t.pos + base }

end Leanify
