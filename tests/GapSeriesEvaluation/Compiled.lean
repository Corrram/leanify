import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Convergent evaluation of formal power series.
Regenerate the pin with

    lake exe leanify prepare tests/GapSeriesEvaluation/article.tex --lean tests/GapSeriesEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSeriesEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSeriesEvaluation "article.tex" "fnv1a64:81e60609a76aae44" with GapSeriesEvaluation.vocabulary
