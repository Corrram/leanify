import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of a symmetric relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricMappedRelationValues/article.tex --lean tests/GapSymmetricMappedRelationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricMappedRelationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricMappedRelationValues "article.tex" "fnv1a64:d278ea1537951d21" with GapSymmetricMappedRelationValues.vocabulary
