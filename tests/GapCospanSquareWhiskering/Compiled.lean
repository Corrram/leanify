import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering a square over a cospan.
Regenerate the pin with

    lake exe leanify prepare tests/GapCospanSquareWhiskering/article.tex --lean tests/GapCospanSquareWhiskering/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCospanSquareWhiskering.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCospanSquareWhiskering "article.tex" "fnv1a64:375f38d6a71e0ef4" with GapCospanSquareWhiskering.vocabulary
