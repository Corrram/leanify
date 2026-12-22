import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness for the product cone of groupoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndexedGroupoidFanValues/article.tex --lean tests/GapIndexedGroupoidFanValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndexedGroupoidFanValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndexedGroupoidFanValues "article.tex" "fnv1a64:3e495479c3b560e4" with GapIndexedGroupoidFanValues.vocabulary
