import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of a mono factorization along an arrow isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapArrowIsoMonoFactorisations/article.tex --lean tests/GapArrowIsoMonoFactorisations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArrowIsoMonoFactorisations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArrowIsoMonoFactorisations "article.tex" "fnv1a64:6f18f87fd3fa02d2" with GapArrowIsoMonoFactorisations.vocabulary
