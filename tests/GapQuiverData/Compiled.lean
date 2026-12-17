import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Symmetrization, wide subquivers and bouquets.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuiverData/article.tex --lean tests/GapQuiverData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuiverData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuiverData "article.tex" "fnv1a64:b5521cc485eea46e" with GapQuiverData.vocabulary
