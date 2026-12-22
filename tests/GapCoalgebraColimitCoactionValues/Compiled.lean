import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components and universal properties for coalgebra diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraColimitCoactionValues/article.tex --lean tests/GapCoalgebraColimitCoactionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraColimitCoactionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraColimitCoactionValues "article.tex" "fnv1a64:9e9345e5b37bc40e" with GapCoalgebraColimitCoactionValues.vocabulary
