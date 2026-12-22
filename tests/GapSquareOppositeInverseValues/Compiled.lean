import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the opposite square equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareOppositeInverseValues/article.tex --lean tests/GapSquareOppositeInverseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareOppositeInverseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareOppositeInverseValues "article.tex" "fnv1a64:d0e8475e62182f1d" with GapSquareOppositeInverseValues.vocabulary
