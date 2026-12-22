import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancelling an isomorphism on the target of a mono factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapTargetFactorisationCancellation/article.tex --lean tests/GapTargetFactorisationCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTargetFactorisationCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTargetFactorisationCancellation "article.tex" "fnv1a64:55b7b024ef36e984" with GapTargetFactorisationCancellation.vocabulary
