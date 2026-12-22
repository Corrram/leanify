import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component equation for a functorial factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorialArrowFactorization/article.tex --lean tests/GapFunctorialArrowFactorization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorialArrowFactorization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorialArrowFactorization "article.tex" "fnv1a64:d3213b88a0e1c26c" with GapFunctorialArrowFactorization.vocabulary
