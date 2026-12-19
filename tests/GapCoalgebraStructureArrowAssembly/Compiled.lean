import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure map of a comonad coalgebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraStructureArrowAssembly/article.tex --lean tests/GapCoalgebraStructureArrowAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraStructureArrowAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraStructureArrowAssembly "article.tex" "fnv1a64:0874ce3ee577d193" with GapCoalgebraStructureArrowAssembly.vocabulary
