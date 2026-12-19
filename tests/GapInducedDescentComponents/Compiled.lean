import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the descent datum of an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedDescentComponents/article.tex --lean tests/GapInducedDescentComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedDescentComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedDescentComponents "article.tex" "fnv1a64:0c353f638bf4fc0d" with GapInducedDescentComponents.vocabulary
