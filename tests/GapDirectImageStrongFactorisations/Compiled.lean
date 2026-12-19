import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of the direct image with a strong factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectImageStrongFactorisations/article.tex --lean tests/GapDirectImageStrongFactorisations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectImageStrongFactorisations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectImageStrongFactorisations "article.tex" "fnv1a64:82d348033b852e8a" with GapDirectImageStrongFactorisations.vocabulary
