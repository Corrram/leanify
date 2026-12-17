import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Node labels and branches.
Regenerate the pin with

    lake exe leanify prepare tests/GapTreePositionsData/article.tex --lean tests/GapTreePositionsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTreePositionsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTreePositionsData "article.tex" "fnv1a64:f8a174835a4bbbbb" with GapTreePositionsData.vocabulary
