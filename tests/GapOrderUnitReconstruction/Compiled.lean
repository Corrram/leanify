import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an ordered group from its units.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderUnitReconstruction/article.tex --lean tests/GapOrderUnitReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderUnitReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderUnitReconstruction "article.tex" "fnv1a64:c3f0e2d33aa47455" with GapOrderUnitReconstruction.vocabulary
