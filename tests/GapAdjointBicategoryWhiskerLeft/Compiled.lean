import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left adjoint component after left whiskering.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjointBicategoryWhiskerLeft/article.tex --lean tests/GapAdjointBicategoryWhiskerLeft/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjointBicategoryWhiskerLeft.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjointBicategoryWhiskerLeft "article.tex" "fnv1a64:cbf522c6a69d3707" with GapAdjointBicategoryWhiskerLeft.vocabulary
