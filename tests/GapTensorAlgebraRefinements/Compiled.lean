import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Algebra maps determined by pure tensors.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorAlgebraRefinements/article.tex --lean tests/GapTensorAlgebraRefinements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorAlgebraRefinements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorAlgebraRefinements "article.tex" "fnv1a64:35aae44f541ba2fc" with GapTensorAlgebraRefinements.vocabulary
