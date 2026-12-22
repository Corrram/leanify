import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of quadratic integers.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuadraticIntegerEvaluations/article.tex --lean tests/GapQuadraticIntegerEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuadraticIntegerEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuadraticIntegerEvaluations "article.tex" "fnv1a64:b815cbc7bed0f28d" with GapQuadraticIntegerEvaluations.vocabulary
