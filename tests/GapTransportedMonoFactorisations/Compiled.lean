import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the middle object of a mono factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedMonoFactorisations/article.tex --lean tests/GapTransportedMonoFactorisations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedMonoFactorisations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedMonoFactorisations "article.tex" "fnv1a64:357a13392de5ca33" with GapTransportedMonoFactorisations.vocabulary
