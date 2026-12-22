import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products in discrete monoidal categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteMonoidalImages/article.tex --lean tests/GapDiscreteMonoidalImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteMonoidalImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteMonoidalImages "article.tex" "fnv1a64:b7cc4a93d908491c" with GapDiscreteMonoidalImages.vocabulary
