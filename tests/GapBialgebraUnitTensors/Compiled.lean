import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit and multiplication of a bialgebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapBialgebraUnitTensors/article.tex --lean tests/GapBialgebraUnitTensors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBialgebraUnitTensors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBialgebraUnitTensors "article.tex" "fnv1a64:75280d0dd6873ea6" with GapBialgebraUnitTensors.vocabulary
