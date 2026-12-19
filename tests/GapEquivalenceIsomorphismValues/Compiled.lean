import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of an isomorphism assembled between equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivalenceIsomorphismValues/article.tex --lean tests/GapEquivalenceIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivalenceIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivalenceIsomorphismValues "article.tex" "fnv1a64:af6b80d538e5a87d" with GapEquivalenceIsomorphismValues.vocabulary
