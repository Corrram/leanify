import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Notation for ordered monoid equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddOrderedTags/article.tex --lean tests/GapAddOrderedTags/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddOrderedTags.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddOrderedTags "article.tex" "fnv1a64:226045cadcf93de7" with GapAddOrderedTags.vocabulary
