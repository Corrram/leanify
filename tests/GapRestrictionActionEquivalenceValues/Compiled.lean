import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the acting monoid by an isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictionActionEquivalenceValues/article.tex --lean tests/GapRestrictionActionEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictionActionEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictionActionEquivalenceValues "article.tex" "fnv1a64:e7b83438ad8ac5d0" with GapRestrictionActionEquivalenceValues.vocabulary
