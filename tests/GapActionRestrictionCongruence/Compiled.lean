import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of an action along equal homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionRestrictionCongruence/article.tex --lean tests/GapActionRestrictionCongruence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionRestrictionCongruence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionRestrictionCongruence "article.tex" "fnv1a64:944f26c3f4453a2b" with GapActionRestrictionCongruence.vocabulary
