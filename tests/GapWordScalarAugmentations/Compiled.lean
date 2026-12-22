import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Augmentation on scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapWordScalarAugmentations/article.tex --lean tests/GapWordScalarAugmentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWordScalarAugmentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWordScalarAugmentations "article.tex" "fnv1a64:bdf6fd2a1b84ca34" with GapWordScalarAugmentations.vocabulary
