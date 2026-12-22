import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a successor square.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteSuccessorSquareValues/article.tex --lean tests/GapTransfiniteSuccessorSquareValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteSuccessorSquareValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteSuccessorSquareValues "article.tex" "fnv1a64:95e16c5d74d3f7ba" with GapTransfiniteSuccessorSquareValues.vocabulary
