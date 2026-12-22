import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating at a transcendental element.
Regenerate the pin with

    lake exe leanify prepare tests/GapTranscendentalEvaluation/article.tex --lean tests/GapTranscendentalEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTranscendentalEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTranscendentalEvaluation "article.tex" "fnv1a64:0f25c5e052804124" with GapTranscendentalEvaluation.vocabulary
