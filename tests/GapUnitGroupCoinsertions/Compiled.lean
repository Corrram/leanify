import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Submonoids recovered from their units.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitGroupCoinsertions/article.tex --lean tests/GapUnitGroupCoinsertions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitGroupCoinsertions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitGroupCoinsertions "article.tex" "fnv1a64:77e6437976f3b725" with GapUnitGroupCoinsertions.vocabulary
