import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in the inverse image of a submonoid functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmonoidFunctorPreimageMembership/article.tex --lean tests/GapSubmonoidFunctorPreimageMembership/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmonoidFunctorPreimageMembership.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmonoidFunctorPreimageMembership "article.tex" "fnv1a64:96172ed846c645c2" with GapSubmonoidFunctorPreimageMembership.vocabulary
