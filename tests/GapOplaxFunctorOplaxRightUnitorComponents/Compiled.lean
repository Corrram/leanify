import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right unit of oplax transformations between oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxFunctorOplaxRightUnitorComponents/article.tex --lean tests/GapOplaxFunctorOplaxRightUnitorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxFunctorOplaxRightUnitorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxFunctorOplaxRightUnitorComponents "article.tex" "fnv1a64:6672b786f8b9e4b5" with GapOplaxFunctorOplaxRightUnitorComponents.vocabulary
