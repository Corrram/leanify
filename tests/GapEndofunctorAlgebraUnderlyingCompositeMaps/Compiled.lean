import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying composite of endofunctor algebra morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndofunctorAlgebraUnderlyingCompositeMaps/article.tex --lean tests/GapEndofunctorAlgebraUnderlyingCompositeMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndofunctorAlgebraUnderlyingCompositeMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndofunctorAlgebraUnderlyingCompositeMaps "article.tex" "fnv1a64:e048d0e1818f7c16" with GapEndofunctorAlgebraUnderlyingCompositeMaps.vocabulary
