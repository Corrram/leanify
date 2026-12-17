import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Complex periods.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexPeriodsData/article.tex --lean tests/GapComplexPeriodsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexPeriodsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexPeriodsData "article.tex" "fnv1a64:63a9f550a645eb58" with GapComplexPeriodsData.vocabulary
