import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise operations on arithmetic functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapArithmeticPointwiseOperations/article.tex --lean tests/GapArithmeticPointwiseOperations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArithmeticPointwiseOperations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArithmeticPointwiseOperations "article.tex" "fnv1a64:75eb6a7d73a66a21" with GapArithmeticPointwiseOperations.vocabulary
