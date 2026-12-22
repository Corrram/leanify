import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping a one arrow diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleArrowDiagramComparisonValues/article.tex --lean tests/GapSingleArrowDiagramComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleArrowDiagramComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleArrowDiagramComparisonValues "article.tex" "fnv1a64:1122490d36f1eafa" with GapSingleArrowDiagramComparisonValues.vocabulary
