import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The upper left component of an opposite square morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeSquareCorners/article.tex --lean tests/GapOppositeSquareCorners/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeSquareCorners.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeSquareCorners "article.tex" "fnv1a64:107d6a1efce641d6" with GapOppositeSquareCorners.vocabulary
