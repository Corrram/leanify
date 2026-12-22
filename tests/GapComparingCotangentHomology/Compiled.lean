import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intrinsic cotangent homology and comparison maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparingCotangentHomology/article.tex --lean tests/GapComparingCotangentHomology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparingCotangentHomology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparingCotangentHomology "article.tex" "fnv1a64:aa1842fa65ff9598" with GapComparingCotangentHomology.vocabulary
