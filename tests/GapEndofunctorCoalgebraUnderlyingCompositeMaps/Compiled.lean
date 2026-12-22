import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying composite of endofunctor coalgebra morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorCoalgebraUnderlyingCompositeMaps/article.tex --lean tests/GapEndofunctorCoalgebraUnderlyingCompositeMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorCoalgebraUnderlyingCompositeMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorCoalgebraUnderlyingCompositeMaps "article.tex" "fnv1a64:ee2c5e1eb6123fe8" with GapEndofunctorCoalgebraUnderlyingCompositeMaps.vocabulary
