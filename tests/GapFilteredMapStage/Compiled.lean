import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component square for a filtered morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredMapStage/article.tex --lean tests/GapFilteredMapStage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredMapStage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredMapStage "article.tex" "fnv1a64:af6187b9516982c7" with GapFilteredMapStage.vocabulary
