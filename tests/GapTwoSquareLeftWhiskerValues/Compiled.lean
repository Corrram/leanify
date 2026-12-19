import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering the left side of a two square.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoSquareLeftWhiskerValues/article.tex --lean tests/GapTwoSquareLeftWhiskerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoSquareLeftWhiskerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoSquareLeftWhiskerValues "article.tex" "fnv1a64:60d532a7d676df65" with GapTwoSquareLeftWhiskerValues.vocabulary
