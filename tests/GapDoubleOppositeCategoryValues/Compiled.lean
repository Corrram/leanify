import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Applying the opposite category equivalence twice.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoubleOppositeCategoryValues/article.tex --lean tests/GapDoubleOppositeCategoryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoubleOppositeCategoryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoubleOppositeCategoryValues "article.tex" "fnv1a64:e218df6968da8350" with GapDoubleOppositeCategoryValues.vocabulary
