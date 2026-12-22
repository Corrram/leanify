import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of arrows under a quotient lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientFunctorImages/article.tex --lean tests/GapQuotientFunctorImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientFunctorImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientFunctorImages "article.tex" "fnv1a64:ce73ccfa50e113f7" with GapQuotientFunctorImages.vocabulary
