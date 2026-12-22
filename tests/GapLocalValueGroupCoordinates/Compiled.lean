import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Value groups of local fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalValueGroupCoordinates/article.tex --lean tests/GapLocalValueGroupCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalValueGroupCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalValueGroupCoordinates "article.tex" "fnv1a64:c0edc837817c59c4" with GapLocalValueGroupCoordinates.vocabulary
