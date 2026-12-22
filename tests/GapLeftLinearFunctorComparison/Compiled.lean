import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action comparison of a left linear functor is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLinearFunctorComparison/article.tex --lean tests/GapLeftLinearFunctorComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLinearFunctorComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLinearFunctorComparison "article.tex" "fnv1a64:8b3e953b77b199f8" with GapLeftLinearFunctorComparison.vocabulary
