import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first projection of a tensor pairing in a cartesian monoidal category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianTensorProjection/article.tex --lean tests/GapCartesianTensorProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianTensorProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianTensorProjection "article.tex" "fnv1a64:ae2ceff78308da00" with GapCartesianTensorProjection.vocabulary
