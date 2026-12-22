import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping an arrow after precomposition with the identity lax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorCompositeIdentityMaps/article.tex --lean tests/GapLaxFunctorCompositeIdentityMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorCompositeIdentityMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorCompositeIdentityMaps "article.tex" "fnv1a64:1d601fc82d505f7a" with GapLaxFunctorCompositeIdentityMaps.vocabulary
