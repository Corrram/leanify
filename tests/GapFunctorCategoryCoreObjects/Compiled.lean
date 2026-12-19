import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action of the core functor on objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorCategoryCoreObjects/article.tex --lean tests/GapFunctorCategoryCoreObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorCategoryCoreObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorCategoryCoreObjects "article.tex" "fnv1a64:3600116c8f801bf5" with GapFunctorCategoryCoreObjects.vocabulary
