import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pushforward along a functor isomorphic to the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousIdentityIsoPushforwardComponents/article.tex --lean tests/GapContinuousIdentityIsoPushforwardComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousIdentityIsoPushforwardComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousIdentityIsoPushforwardComponents "article.tex" "fnv1a64:b4fd649c60ce0425" with GapContinuousIdentityIsoPushforwardComponents.vocabulary
