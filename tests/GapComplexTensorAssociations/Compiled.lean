import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Associativity of complex tensor products.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexTensorAssociations/article.tex --lean tests/GapComplexTensorAssociations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexTensorAssociations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexTensorAssociations "article.tex" "fnv1a64:3f04eb2951b68eb2" with GapComplexTensorAssociations.vocabulary
