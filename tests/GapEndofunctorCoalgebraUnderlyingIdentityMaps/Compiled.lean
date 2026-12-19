import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying identity of an endofunctor coalgebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorCoalgebraUnderlyingIdentityMaps/article.tex --lean tests/GapEndofunctorCoalgebraUnderlyingIdentityMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorCoalgebraUnderlyingIdentityMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorCoalgebraUnderlyingIdentityMaps "article.tex" "fnv1a64:27a4ec5e38da0c51" with GapEndofunctorCoalgebraUnderlyingIdentityMaps.vocabulary
