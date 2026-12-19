import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a square whiskered along the bottom.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareWhiskerBottomComponents/article.tex --lean tests/GapSquareWhiskerBottomComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareWhiskerBottomComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareWhiskerBottomComponents "article.tex" "fnv1a64:8f3ab9a253b4e5a6" with GapSquareWhiskerBottomComponents.vocabulary
