import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bounds and specifications for square-factor search.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareFactorBounds/article.tex --lean tests/GapSquareFactorBounds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareFactorBounds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareFactorBounds "article.tex" "fnv1a64:b4967fd1bc8b4d97" with GapSquareFactorBounds.vocabulary
