import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancelling an isomorphism on the source of a mono factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapSourceFactorisationCancellation/article.tex --lean tests/GapSourceFactorisationCancellation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSourceFactorisationCancellation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSourceFactorisationCancellation "article.tex" "fnv1a64:80b1fd1637a8c05c" with GapSourceFactorisationCancellation.vocabulary
