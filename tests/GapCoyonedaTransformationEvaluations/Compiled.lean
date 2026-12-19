import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coyoneda evaluation on a transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaTransformationEvaluations/article.tex --lean tests/GapCoyonedaTransformationEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaTransformationEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaTransformationEvaluations "article.tex" "fnv1a64:60d2b13862c21eb9" with GapCoyonedaTransformationEvaluations.vocabulary
