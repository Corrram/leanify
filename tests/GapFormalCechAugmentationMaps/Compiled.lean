import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The augmentation of the formal Cech comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCechAugmentationMaps/article.tex --lean tests/GapFormalCechAugmentationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCechAugmentationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCechAugmentationMaps "article.tex" "fnv1a64:37455b75d38d9a19" with GapFormalCechAugmentationMaps.vocabulary
