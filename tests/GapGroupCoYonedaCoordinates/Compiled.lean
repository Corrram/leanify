import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coyoneda on commutative groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupCoYonedaCoordinates/article.tex --lean tests/GapGroupCoYonedaCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupCoYonedaCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupCoYonedaCoordinates "article.tex" "fnv1a64:236d1da8e31e7dcd" with GapGroupCoYonedaCoordinates.vocabulary
