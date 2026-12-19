import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering both vertical edges of a two square.
Regenerate the pin with

    lake exe leanify prepare tests/GapVerticalTwoSquareWhiskering/article.tex --lean tests/GapVerticalTwoSquareWhiskering/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVerticalTwoSquareWhiskering.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVerticalTwoSquareWhiskering "article.tex" "fnv1a64:e05c0d78fe433ddf" with GapVerticalTwoSquareWhiskering.vocabulary
