import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and tensor products of additive monoid algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddMonoidTensorProducts/article.tex --lean tests/GapAddMonoidTensorProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddMonoidTensorProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddMonoidTensorProducts "article.tex" "fnv1a64:141766e9e7eb11a9" with GapAddMonoidTensorProducts.vocabulary
