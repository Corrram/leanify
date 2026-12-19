import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The morphism corresponding to an algebra map.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraCoalgebraArrows/article.tex --lean tests/GapAlgebraCoalgebraArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraCoalgebraArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraCoalgebraArrows "article.tex" "fnv1a64:5f10f43fad5a2674" with GapAlgebraCoalgebraArrows.vocabulary
