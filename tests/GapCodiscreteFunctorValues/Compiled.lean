import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The object map of the functor on codiscrete categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCodiscreteFunctorValues/article.tex --lean tests/GapCodiscreteFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCodiscreteFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCodiscreteFunctorValues "article.tex" "fnv1a64:515a6458e0fa0c7a" with GapCodiscreteFunctorValues.vocabulary
