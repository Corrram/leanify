import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Suprema of increasing sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapOmegaSupremumEvaluations/article.tex --lean tests/GapOmegaSupremumEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOmegaSupremumEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOmegaSupremumEvaluations "article.tex" "fnv1a64:50507b59f2e3c3ef" with GapOmegaSupremumEvaluations.vocabulary
