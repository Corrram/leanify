import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity preservation of a normalized lax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictlyUnitaryLaxFunctorCoreIdentity/article.tex --lean tests/GapStrictlyUnitaryLaxFunctorCoreIdentity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictlyUnitaryLaxFunctorCoreIdentity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictlyUnitaryLaxFunctorCoreIdentity "article.tex" "fnv1a64:5b9f420be91631ce" with GapStrictlyUnitaryLaxFunctorCoreIdentity.vocabulary
