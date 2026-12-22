import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action on squares of a natural transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareFunctorMapValues/article.tex --lean tests/GapSquareFunctorMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareFunctorMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareFunctorMapValues "article.tex" "fnv1a64:5fcbb8e7aa5f501b" with GapSquareFunctorMapValues.vocabulary
