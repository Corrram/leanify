import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The relation index of a lift into two hypercovers.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverIntersectionIndexValues/article.tex --lean tests/GapHypercoverIntersectionIndexValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverIntersectionIndexValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverIntersectionIndexValues "article.tex" "fnv1a64:5691cc10977406b6" with GapHypercoverIntersectionIndexValues.vocabulary
