import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a map descending from a multicofork.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulticoforkDescentComponents/article.tex --lean tests/GapMulticoforkDescentComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulticoforkDescentComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulticoforkDescentComponents "article.tex" "fnv1a64:3f90838290c87926" with GapMulticoforkDescentComponents.vocabulary
