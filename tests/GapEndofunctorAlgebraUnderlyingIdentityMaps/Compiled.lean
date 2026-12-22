import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying identity of an endofunctor algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorAlgebraUnderlyingIdentityMaps/article.tex --lean tests/GapEndofunctorAlgebraUnderlyingIdentityMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorAlgebraUnderlyingIdentityMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorAlgebraUnderlyingIdentityMaps "article.tex" "fnv1a64:d57b63039fa67967" with GapEndofunctorAlgebraUnderlyingIdentityMaps.vocabulary
