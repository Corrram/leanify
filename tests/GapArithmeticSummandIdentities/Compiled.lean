import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arithmetic functions and sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapArithmeticSummandIdentities/article.tex --lean tests/GapArithmeticSummandIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArithmeticSummandIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArithmeticSummandIdentities "article.tex" "fnv1a64:c4abbd9b97dd5a17" with GapArithmeticSummandIdentities.vocabulary
