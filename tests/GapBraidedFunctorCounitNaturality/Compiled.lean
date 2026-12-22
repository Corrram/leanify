import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the counit of the braided functor equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapBraidedFunctorCounitNaturality/article.tex --lean tests/GapBraidedFunctorCounitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBraidedFunctorCounitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBraidedFunctorCounitNaturality "article.tex" "fnv1a64:91e7a8b43b6536a1" with GapBraidedFunctorCounitNaturality.vocabulary
