import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action square of an internal module map.
Regenerate the pin with

    lake exe leanify prepare tests/GapModActionSquare/article.tex --lean tests/GapModActionSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModActionSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModActionSquare "article.tex" "fnv1a64:297bd6b62e4565b0" with GapModActionSquare.vocabulary
