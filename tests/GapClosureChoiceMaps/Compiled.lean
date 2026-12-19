import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Choice maps for closed subsets.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosureChoiceMaps/article.tex --lean tests/GapClosureChoiceMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosureChoiceMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosureChoiceMaps "article.tex" "fnv1a64:d5dd04467c6c718e" with GapClosureChoiceMaps.vocabulary
