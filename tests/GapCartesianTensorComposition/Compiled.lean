import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition and cartesian tensor products.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianTensorComposition/article.tex --lean tests/GapCartesianTensorComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianTensorComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianTensorComposition "article.tex" "fnv1a64:e280c78584ec3b18" with GapCartesianTensorComposition.vocabulary
