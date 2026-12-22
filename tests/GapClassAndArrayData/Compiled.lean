import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Classes and indexed arrays.
Regenerate the pin with

    lake exe leanify prepare tests/GapClassAndArrayData/article.tex --lean tests/GapClassAndArrayData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClassAndArrayData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClassAndArrayData "article.tex" "fnv1a64:5990e458f2c1a039" with GapClassAndArrayData.vocabulary
