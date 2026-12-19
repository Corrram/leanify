import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering the right side of a two square.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoSquareRightWhiskerValues/article.tex --lean tests/GapTwoSquareRightWhiskerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoSquareRightWhiskerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoSquareRightWhiskerValues "article.tex" "fnv1a64:69768dfb71b02734" with GapTwoSquareRightWhiskerValues.vocabulary
