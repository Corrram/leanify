import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping a two arrow diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoubleArrowDiagramComparisonValues/article.tex --lean tests/GapDoubleArrowDiagramComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoubleArrowDiagramComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoubleArrowDiagramComparisonValues "article.tex" "fnv1a64:5b73e8292c960630" with GapDoubleArrowDiagramComparisonValues.vocabulary
