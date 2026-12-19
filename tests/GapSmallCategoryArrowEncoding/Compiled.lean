import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Decoding the encoding of an arrow in a set encoded category.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallCategoryArrowEncoding/article.tex --lean tests/GapSmallCategoryArrowEncoding/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallCategoryArrowEncoding.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallCategoryArrowEncoding "article.tex" "fnv1a64:ccc75e5c02863d2a" with GapSmallCategoryArrowEncoding.vocabulary
