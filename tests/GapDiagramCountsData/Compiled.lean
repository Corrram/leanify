import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Counting steps, cells and cuts.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagramCountsData/article.tex --lean tests/GapDiagramCountsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagramCountsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagramCountsData "article.tex" "fnv1a64:6058d1f4320e271a" with GapDiagramCountsData.vocabulary
