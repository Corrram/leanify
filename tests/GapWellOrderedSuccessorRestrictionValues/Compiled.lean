import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a successor extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapWellOrderedSuccessorRestrictionValues/article.tex --lean tests/GapWellOrderedSuccessorRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWellOrderedSuccessorRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWellOrderedSuccessorRestrictionValues "article.tex" "fnv1a64:3b94f4da9f449a4d" with GapWellOrderedSuccessorRestrictionValues.vocabulary
