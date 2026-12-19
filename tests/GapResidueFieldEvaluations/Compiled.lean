import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of global sections at a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapResidueFieldEvaluations/article.tex --lean tests/GapResidueFieldEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResidueFieldEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResidueFieldEvaluations "article.tex" "fnv1a64:15cafe25e1db2eab" with GapResidueFieldEvaluations.vocabulary
