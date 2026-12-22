import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Dual tensors and linear maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteRepresentationTensors/article.tex --lean tests/GapFiniteRepresentationTensors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteRepresentationTensors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteRepresentationTensors "article.tex" "fnv1a64:e6400343feaa1119" with GapFiniteRepresentationTensors.vocabulary
