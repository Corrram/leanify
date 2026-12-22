import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Retractions and endomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryModels/article.tex --lean tests/GapBicategoryModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryModels "article.tex" "fnv1a64:5cf9e08c3ed00818" with GapBicategoryModels.vocabulary
