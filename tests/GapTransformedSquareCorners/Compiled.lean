import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The corners of a square transformed by naturality.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransformedSquareCorners/article.tex --lean tests/GapTransformedSquareCorners/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransformedSquareCorners.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransformedSquareCorners "article.tex" "fnv1a64:c9bcf9b028159f80" with GapTransformedSquareCorners.vocabulary
