import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation on generators.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentedGeneratorEvaluations/article.tex --lean tests/GapPresentedGeneratorEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentedGeneratorEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentedGeneratorEvaluations "article.tex" "fnv1a64:ea6ff374c1480245" with GapPresentedGeneratorEvaluations.vocabulary
