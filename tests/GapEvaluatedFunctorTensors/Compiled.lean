import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a tensor of natural transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapEvaluatedFunctorTensors/article.tex --lean tests/GapEvaluatedFunctorTensors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEvaluatedFunctorTensors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEvaluatedFunctorTensors "article.tex" "fnv1a64:088e5748280b5d2b" with GapEvaluatedFunctorTensors.vocabulary
