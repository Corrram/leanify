import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology of a split short complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitShortHomology/article.tex --lean tests/GapSplitShortHomology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitShortHomology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitShortHomology "article.tex" "fnv1a64:4d6b858ba5a291f8" with GapSplitShortHomology.vocabulary
