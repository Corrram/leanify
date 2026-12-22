import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Testing with representables.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentableSquareComparisons/article.tex --lean tests/GapRepresentableSquareComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentableSquareComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentableSquareComparisons "article.tex" "fnv1a64:cdb7c760a0b024ac" with GapRepresentableSquareComparisons.vocabulary
