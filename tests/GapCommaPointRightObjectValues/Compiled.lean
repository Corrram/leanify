import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right component under the comma equivalence over a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaPointRightObjectValues/article.tex --lean tests/GapCommaPointRightObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaPointRightObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaPointRightObjectValues "article.tex" "fnv1a64:d8e180c7528012af" with GapCommaPointRightObjectValues.vocabulary
