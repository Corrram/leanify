import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the fields `hyperbolic`, `complex` and `combinatorics` added from the
ledger of what Mathlib has (`mathlib-gap/ledger.tsv`): `\operatorname{arsinh}`,
`\operatorname{arcosh}` and `\operatorname{artanh}` with their domains, `\cos` and `\sin` of a
complex number, the central binomial coefficients, the double factorial and the falling and
rising factorials. Regenerate the pin with

    lake exe leanify prepare tests/GapNumbers/article.tex --lean tests/GapNumbers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `hyperbolic`, `complex` and
`combinatorics`. -/
def GapNumbers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["hyperbolic", "complex", "combinatorics"]

#leanify_article GapNumbers "article.tex" "fnv1a64:d9c55cb2ac5f0db7" with GapNumbers.vocabulary
