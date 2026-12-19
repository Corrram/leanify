import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrow obtained by changing the left functor of a comma category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaLeftComparisonArrows/article.tex --lean tests/GapCommaLeftComparisonArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaLeftComparisonArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaLeftComparisonArrows "article.tex" "fnv1a64:4ff4660959f44fc2" with GapCommaLeftComparisonArrows.vocabulary
