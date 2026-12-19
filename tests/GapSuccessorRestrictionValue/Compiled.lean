import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a successor extension recovers its original value.
Regenerate the pin with

    lake exe leanify prepare tests/GapSuccessorRestrictionValue/article.tex --lean tests/GapSuccessorRestrictionValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSuccessorRestrictionValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSuccessorRestrictionValue "article.tex" "fnv1a64:eafd4a4216f6d9be" with GapSuccessorRestrictionValue.vocabulary
