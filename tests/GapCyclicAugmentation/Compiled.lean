import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The augmentation of the periodic resolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclicAugmentation/article.tex --lean tests/GapCyclicAugmentation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclicAugmentation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclicAugmentation "article.tex" "fnv1a64:ce621451b93b139c" with GapCyclicAugmentation.vocabulary
