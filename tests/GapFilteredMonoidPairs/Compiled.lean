import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and sums in filtered colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredMonoidPairs/article.tex --lean tests/GapFilteredMonoidPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredMonoidPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredMonoidPairs "article.tex" "fnv1a64:eaa1cce9aee246e7" with GapFilteredMonoidPairs.vocabulary
