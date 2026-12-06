import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the fields `numbers`, `arithmetic` and `combinatorics` added from the ledger of what Mathlib has (`mathlib-gap/ledger.tsv`): Roots by the factorization, bitwise operations, the Pell sequence, the positive Bernoulli numbers and other functions of integers from Mathlib.
Regenerate the pin with

    lake exe leanify prepare tests/GapArithmetic4/article.tex --lean tests/GapArithmetic4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `numbers`, `arithmetic` and `combinatorics`. (The fields are listed here, not in the article:
`lake exe leanify prepare` changes the pin only.) -/
def GapArithmetic4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "arithmetic", "combinatorics"]

#leanify_article GapArithmetic4 "article.tex" "fnv1a64:6334f8aea56d0d0c" with GapArithmetic4.vocabulary
