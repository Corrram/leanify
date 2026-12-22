import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit comparison of the identity oplax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxIdentityUnitComparison/article.tex --lean tests/GapOplaxIdentityUnitComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxIdentityUnitComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxIdentityUnitComparison "article.tex" "fnv1a64:c853becdf9533d2f" with GapOplaxIdentityUnitComparison.vocabulary
