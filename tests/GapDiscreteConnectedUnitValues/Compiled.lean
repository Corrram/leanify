import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A connected discrete category has one object.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteConnectedUnitValues/article.tex --lean tests/GapDiscreteConnectedUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteConnectedUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteConnectedUnitValues "article.tex" "fnv1a64:bd6511eef847cc53" with GapDiscreteConnectedUnitValues.vocabulary
