import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering both horizontal edges of a two square.
Regenerate the pin with

    lake exe leanify prepare tests/GapHorizontalTwoSquareWhiskering/article.tex --lean tests/GapHorizontalTwoSquareWhiskering/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHorizontalTwoSquareWhiskering.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHorizontalTwoSquareWhiskering "article.tex" "fnv1a64:c2babb715c31e579" with GapHorizontalTwoSquareWhiskering.vocabulary
