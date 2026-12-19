import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a slice object from a product coalgebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapOverCoalgebraReconstruction/article.tex --lean tests/GapOverCoalgebraReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOverCoalgebraReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOverCoalgebraReconstruction "article.tex" "fnv1a64:1809b0c9b33e3791" with GapOverCoalgebraReconstruction.vocabulary
