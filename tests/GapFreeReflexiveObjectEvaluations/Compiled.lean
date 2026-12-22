import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation on generators of a free reflexive category.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeReflexiveObjectEvaluations/article.tex --lean tests/GapFreeReflexiveObjectEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeReflexiveObjectEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeReflexiveObjectEvaluations "article.tex" "fnv1a64:587c9ae72630779b" with GapFreeReflexiveObjectEvaluations.vocabulary
