import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right unit of lax transformations between lax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxFunctorLaxRightUnitorComponents/article.tex --lean tests/GapLaxFunctorLaxRightUnitorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxFunctorLaxRightUnitorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxFunctorLaxRightUnitorComponents "article.tex" "fnv1a64:787384afaf32695f" with GapLaxFunctorLaxRightUnitorComponents.vocabulary
