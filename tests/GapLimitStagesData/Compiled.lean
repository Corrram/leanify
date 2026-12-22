import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Distances from limit stages.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitStagesData/article.tex --lean tests/GapLimitStagesData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitStagesData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitStagesData "article.tex" "fnv1a64:b8b46b792a997c18" with GapLimitStagesData.vocabulary
