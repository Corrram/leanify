import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating commutative bialgebra equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapBialgebraCategoryEvaluation/article.tex --lean tests/GapBialgebraCategoryEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBialgebraCategoryEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBialgebraCategoryEvaluation "article.tex" "fnv1a64:811d0e94dbc60d6c" with GapBialgebraCategoryEvaluation.vocabulary
