import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Yoneda evaluation on a transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaTransformationEvaluations/article.tex --lean tests/GapYonedaTransformationEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaTransformationEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaTransformationEvaluations "article.tex" "fnv1a64:7dcc23ab70008753" with GapYonedaTransformationEvaluations.vocabulary
