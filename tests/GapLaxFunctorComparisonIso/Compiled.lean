import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of the composition isomorphism of the lax functor with its comparison map.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorComparisonIso/article.tex --lean tests/GapLaxFunctorComparisonIso/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorComparisonIso.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorComparisonIso "article.tex" "fnv1a64:02d460bff6bf1125" with GapLaxFunctorComparisonIso.vocabulary
