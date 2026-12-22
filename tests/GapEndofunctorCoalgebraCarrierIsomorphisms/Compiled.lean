import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of an endofunctor coalgebra isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorCoalgebraCarrierIsomorphisms/article.tex --lean tests/GapEndofunctorCoalgebraCarrierIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorCoalgebraCarrierIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorCoalgebraCarrierIsomorphisms "article.tex" "fnv1a64:766dcce958ef0a51" with GapEndofunctorCoalgebraCarrierIsomorphisms.vocabulary
