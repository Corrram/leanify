import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normalization of an identity following a path.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeBicategoryUnitNormalization/article.tex --lean tests/GapFreeBicategoryUnitNormalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeBicategoryUnitNormalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeBicategoryUnitNormalization "article.tex" "fnv1a64:5547ce6c71944012" with GapFreeBicategoryUnitNormalization.vocabulary
