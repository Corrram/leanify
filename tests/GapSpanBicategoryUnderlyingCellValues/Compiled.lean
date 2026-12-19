import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The apex arrow of a cell between spans.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpanBicategoryUnderlyingCellValues/article.tex --lean tests/GapSpanBicategoryUnderlyingCellValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpanBicategoryUnderlyingCellValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpanBicategoryUnderlyingCellValues "article.tex" "fnv1a64:a50b18c455c30bd9" with GapSpanBicategoryUnderlyingCellValues.vocabulary
