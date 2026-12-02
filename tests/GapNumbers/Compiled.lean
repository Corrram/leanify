import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the fields `hyperbolic`, `complex`, `combinatorics`, `arithmetic` and
`special` added from the ledger of what Mathlib has (`mathlib-gap/ledger.tsv`):
`\operatorname{arsinh}`, `\operatorname{arcosh}` and `\operatorname{artanh}` with their
domains, the complex `\cos`, `\sin`, `\cosh`, `\sinh`, `\tanh`, `\tan`, `\arg` and `\log`, the
central binomial coefficients, the double factorial, the falling and rising factorials, the
primorial, the Jacobi symbol and the logarithm to a base. Regenerate the pin with

    lake exe leanify prepare tests/GapNumbers/article.tex --lean tests/GapNumbers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `hyperbolic`, `complex`,
`combinatorics`, `arithmetic` and `special`. (The fields are listed here, not in the article:
`lake exe leanify prepare` changes the pin only.) -/
def GapNumbers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["hyperbolic", "complex", "combinatorics", "arithmetic", "special"]

#leanify_article GapNumbers "article.tex" "fnv1a64:8eb3a13506c84a82" with GapNumbers.vocabulary
