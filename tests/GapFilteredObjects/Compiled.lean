import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filtrations and their morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredObjects/article.tex --lean tests/GapFilteredObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredObjects "article.tex" "fnv1a64:3070acd9bbaf2f7b" with GapFilteredObjects.vocabulary
