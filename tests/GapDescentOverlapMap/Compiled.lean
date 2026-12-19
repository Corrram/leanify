import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The transition map of descent data over a chosen double overlap.
Regenerate the pin with

    lake exe leanify prepare tests/GapDescentOverlapMap/article.tex --lean tests/GapDescentOverlapMap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDescentOverlapMap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDescentOverlapMap "article.tex" "fnv1a64:df7157b959e0fa3c" with GapDescentOverlapMap.vocabulary
