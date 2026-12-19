import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Replacing the legs of a mono factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoFactorisationCopies/article.tex --lean tests/GapMonoFactorisationCopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoFactorisationCopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoFactorisationCopies "article.tex" "fnv1a64:3381c1ff1eb1a41e" with GapMonoFactorisationCopies.vocabulary
