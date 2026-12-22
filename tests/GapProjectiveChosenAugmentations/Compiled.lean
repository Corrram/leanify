import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Augmentations of resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveChosenAugmentations/article.tex --lean tests/GapProjectiveChosenAugmentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveChosenAugmentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveChosenAugmentations "article.tex" "fnv1a64:de50299cd9d4924c" with GapProjectiveChosenAugmentations.vocabulary
