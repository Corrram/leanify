import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The square of image inclusions for a commutative square.
Regenerate the pin with

    lake exe leanify prepare tests/GapImageMapSquare/article.tex --lean tests/GapImageMapSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImageMapSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImageMapSquare "article.tex" "fnv1a64:24f7e060711c15e1" with GapImageMapSquare.vocabulary
