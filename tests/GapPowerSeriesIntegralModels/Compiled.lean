import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral elements in the Laurent series field.
Regenerate the pin with

    lake exe leanify prepare tests/GapPowerSeriesIntegralModels/article.tex --lean tests/GapPowerSeriesIntegralModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPowerSeriesIntegralModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPowerSeriesIntegralModels "article.tex" "fnv1a64:c881bbbe992bba9f" with GapPowerSeriesIntegralModels.vocabulary
