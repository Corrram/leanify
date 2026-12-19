import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorisation through a member of a generating family.
Regenerate the pin with

    lake exe leanify prepare tests/GapSieveFamilyFactorisations/article.tex --lean tests/GapSieveFamilyFactorisations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSieveFamilyFactorisations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSieveFamilyFactorisations "article.tex" "fnv1a64:b9a6c619d311682a" with GapSieveFamilyFactorisations.vocabulary
