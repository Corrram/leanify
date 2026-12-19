import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Module inclusions through finite stages.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteStageInclusions/article.tex --lean tests/GapFiniteStageInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteStageInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteStageInclusions "article.tex" "fnv1a64:5d64d93466df3224" with GapFiniteStageInclusions.vocabulary
