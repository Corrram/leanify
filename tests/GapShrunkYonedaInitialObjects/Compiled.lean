import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapShrunkYonedaInitialObjects/article.tex --lean tests/GapShrunkYonedaInitialObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShrunkYonedaInitialObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShrunkYonedaInitialObjects "article.tex" "fnv1a64:d165920e3d3a82b6" with GapShrunkYonedaInitialObjects.vocabulary
