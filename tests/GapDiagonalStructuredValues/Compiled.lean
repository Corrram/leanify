import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The second leg of a diagonal structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagonalStructuredValues/article.tex --lean tests/GapDiagonalStructuredValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagonalStructuredValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagonalStructuredValues "article.tex" "fnv1a64:9fab834a70408849" with GapDiagonalStructuredValues.vocabulary
