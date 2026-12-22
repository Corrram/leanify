import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Augmentation and truncation in degree zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainAugmentations/article.tex --lean tests/GapCochainAugmentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainAugmentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainAugmentations "article.tex" "fnv1a64:ee9b89f0e94fdb73" with GapCochainAugmentations.vocabulary
