import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component map of a natural transformation as a linear map.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearComponentEvaluationValues/article.tex --lean tests/GapLinearComponentEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearComponentEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearComponentEvaluationValues "article.tex" "fnv1a64:34b81c8f4f22687d" with GapLinearComponentEvaluationValues.vocabulary
