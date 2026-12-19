import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a natural idempotent.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiDiagramEvaluation/article.tex --lean tests/GapKaroubiDiagramEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiDiagramEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiDiagramEvaluation "article.tex" "fnv1a64:89fbd74cb5b9c44f" with GapKaroubiDiagramEvaluation.vocabulary
