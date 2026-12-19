import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Oriented HNN subgroup isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrientedHnnMaps/article.tex --lean tests/GapOrientedHnnMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrientedHnnMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrientedHnnMaps "article.tex" "fnv1a64:ba457e9c0e5a640c" with GapOrientedHnnMaps.vocabulary
