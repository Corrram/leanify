import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A wide subcategory includes each arrow by its underlying map.
Regenerate the pin with

    lake exe leanify prepare tests/GapWideSubcategoryArrowValues/article.tex --lean tests/GapWideSubcategoryArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWideSubcategoryArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWideSubcategoryArrowValues "article.tex" "fnv1a64:b1928664e30c590a" with GapWideSubcategoryArrowValues.vocabulary
