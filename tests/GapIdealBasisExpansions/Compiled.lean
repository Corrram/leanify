import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear combinations with ideal coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealBasisExpansions/article.tex --lean tests/GapIdealBasisExpansions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealBasisExpansions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealBasisExpansions "article.tex" "fnv1a64:ccb91b4d9bacc767" with GapIdealBasisExpansions.vocabulary
