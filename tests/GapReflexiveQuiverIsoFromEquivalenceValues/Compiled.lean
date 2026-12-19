import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the isomorphism induced by a reflexive quiver equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflexiveQuiverIsoFromEquivalenceValues/article.tex --lean tests/GapReflexiveQuiverIsoFromEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflexiveQuiverIsoFromEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflexiveQuiverIsoFromEquivalenceValues "article.tex" "fnv1a64:3831872bf38efa88" with GapReflexiveQuiverIsoFromEquivalenceValues.vocabulary
