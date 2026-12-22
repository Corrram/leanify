import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Abelian duality.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianArrowOpOp/article.tex --lean tests/GapAbelianArrowOpOp/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianArrowOpOp.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianArrowOpOp "article.tex" "fnv1a64:4b1cecc2aaa1ef5c" with GapAbelianArrowOpOp.vocabulary
