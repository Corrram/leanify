import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Abelian duality.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianArrowUnopOp/article.tex --lean tests/GapAbelianArrowUnopOp/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianArrowUnopOp.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianArrowUnopOp "article.tex" "fnv1a64:68fbcb5336b74fc8" with GapAbelianArrowUnopOp.vocabulary
