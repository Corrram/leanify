import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The refinement associated to a restriction of covering indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverIndexRestrictionValues/article.tex --lean tests/GapPrecoverIndexRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverIndexRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverIndexRestrictionValues "article.tex" "fnv1a64:98ba31fbc8713d80" with GapPrecoverIndexRestrictionValues.vocabulary
