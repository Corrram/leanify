import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functors from disjoint unions.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointFunctorFamilies/article.tex --lean tests/GapDisjointFunctorFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointFunctorFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointFunctorFamilies "article.tex" "fnv1a64:068b8d94406f562b" with GapDisjointFunctorFamilies.vocabulary
