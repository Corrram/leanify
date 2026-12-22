import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Circle operations on products.
Regenerate the pin with

    lake exe leanify prepare tests/GapCircleMonoidProducts/article.tex --lean tests/GapCircleMonoidProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCircleMonoidProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCircleMonoidProducts "article.tex" "fnv1a64:6a835bf3d58a36aa" with GapCircleMonoidProducts.vocabulary
