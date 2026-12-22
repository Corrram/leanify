import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit of a right lift from a given cell.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftConstructedCounits/article.tex --lean tests/GapRightLiftConstructedCounits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftConstructedCounits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftConstructedCounits "article.tex" "fnv1a64:c9cbba264df49cc1" with GapRightLiftConstructedCounits.vocabulary
