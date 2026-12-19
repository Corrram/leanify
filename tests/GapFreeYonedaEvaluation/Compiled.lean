import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation on the identity summand.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeYonedaEvaluation/article.tex --lean tests/GapFreeYonedaEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeYonedaEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeYonedaEvaluation "article.tex" "fnv1a64:339be839a4604075" with GapFreeYonedaEvaluation.vocabulary
