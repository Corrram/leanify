import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects and endomorphism codes.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoryCodeMaps/article.tex --lean tests/GapCategoryCodeMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoryCodeMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoryCodeMaps "article.tex" "fnv1a64:8a3b116e21a7dbf4" with GapCategoryCodeMaps.vocabulary
