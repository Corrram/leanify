import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of equivalence cancellations.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivalenceCancellation/article.tex --lean tests/GapEquivalenceCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivalenceCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivalenceCancellation "article.tex" "fnv1a64:fe3adf930804af6a" with GapEquivalenceCancellation.vocabulary
