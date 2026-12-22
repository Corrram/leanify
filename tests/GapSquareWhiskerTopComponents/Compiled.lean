import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a square whiskered along the top.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareWhiskerTopComponents/article.tex --lean tests/GapSquareWhiskerTopComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareWhiskerTopComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareWhiskerTopComponents "article.tex" "fnv1a64:004c7d52953f76f2" with GapSquareWhiskerTopComponents.vocabulary
