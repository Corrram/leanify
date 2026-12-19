import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of an endofunctor algebra isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorAlgebraCarrierIsomorphisms/article.tex --lean tests/GapEndofunctorAlgebraCarrierIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorAlgebraCarrierIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorAlgebraCarrierIsomorphisms "article.tex" "fnv1a64:1ea63c471a679cf1" with GapEndofunctorAlgebraCarrierIsomorphisms.vocabulary
