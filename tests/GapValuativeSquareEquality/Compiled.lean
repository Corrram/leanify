import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of generic and special maps in a family of valuative squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuativeSquareEquality/article.tex --lean tests/GapValuativeSquareEquality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuativeSquareEquality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuativeSquareEquality "article.tex" "fnv1a64:d0c8b72bc17a0a6b" with GapValuativeSquareEquality.vocabulary
