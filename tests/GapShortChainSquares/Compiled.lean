import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Squares between single arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapShortChainSquares/article.tex --lean tests/GapShortChainSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShortChainSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShortChainSquares "article.tex" "fnv1a64:960027366837339a" with GapShortChainSquares.vocabulary
