import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Legs of a cocone of directed subsets.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedPosetCoconeInclusions/article.tex --lean tests/GapDirectedPosetCoconeInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedPosetCoconeInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedPosetCoconeInclusions "article.tex" "fnv1a64:c4e63e8f2065f5dd" with GapDirectedPosetCoconeInclusions.vocabulary
