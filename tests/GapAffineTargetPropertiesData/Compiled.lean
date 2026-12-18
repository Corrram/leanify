import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Properties over affine targets.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineTargetPropertiesData/article.tex --lean tests/GapAffineTargetPropertiesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineTargetPropertiesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineTargetPropertiesData "article.tex" "fnv1a64:465054b4a3aba42f" with GapAffineTargetPropertiesData.vocabulary
