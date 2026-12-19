import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentations of direct sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapPlacedModuleGenerators/article.tex --lean tests/GapPlacedModuleGenerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPlacedModuleGenerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPlacedModuleGenerators "article.tex" "fnv1a64:606b6f6317002c84" with GapPlacedModuleGenerators.vocabulary
