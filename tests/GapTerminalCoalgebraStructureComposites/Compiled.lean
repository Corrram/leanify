import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure isomorphism of a terminal coalgebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalCoalgebraStructureComposites/article.tex --lean tests/GapTerminalCoalgebraStructureComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalCoalgebraStructureComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalCoalgebraStructureComposites "article.tex" "fnv1a64:442edbcbabde792d" with GapTerminalCoalgebraStructureComposites.vocabulary
