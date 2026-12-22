import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Augmentations of free resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationResolutionAugmentations/article.tex --lean tests/GapRepresentationResolutionAugmentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationResolutionAugmentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationResolutionAugmentations "article.tex" "fnv1a64:fd4c7c4c6f8dfcfd" with GapRepresentationResolutionAugmentations.vocabulary
