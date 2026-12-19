import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left triangle identity for a bicategorical adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalAdjointTriangle/article.tex --lean tests/GapBicategoricalAdjointTriangle/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalAdjointTriangle.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalAdjointTriangle "article.tex" "fnv1a64:b78fe62149814cf3" with GapBicategoricalAdjointTriangle.vocabulary
