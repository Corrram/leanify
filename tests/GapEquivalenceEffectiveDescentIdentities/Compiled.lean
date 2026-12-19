import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent of the equivalence transported effective family along itself.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivalenceEffectiveDescentIdentities/article.tex --lean tests/GapEquivalenceEffectiveDescentIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivalenceEffectiveDescentIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivalenceEffectiveDescentIdentities "article.tex" "fnv1a64:022b77c0e5a16588" with GapEquivalenceEffectiveDescentIdentities.vocabulary
