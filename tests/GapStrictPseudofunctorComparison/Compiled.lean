import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composition comparison of a strict pseudofunctor is the canonical isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictPseudofunctorComparison/article.tex --lean tests/GapStrictPseudofunctorComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictPseudofunctorComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictPseudofunctorComparison "article.tex" "fnv1a64:28905377aa2ea34a" with GapStrictPseudofunctorComparison.vocabulary
