import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and tensor products of monoid algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidTensorProducts/article.tex --lean tests/GapMonoidTensorProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidTensorProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidTensorProducts "article.tex" "fnv1a64:76241398480d6075" with GapMonoidTensorProducts.vocabulary
