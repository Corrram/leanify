import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): First and last darts of a walk.
Regenerate the pin with

    lake exe leanify prepare tests/GapWalkDarts/article.tex --lean tests/GapWalkDarts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWalkDarts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWalkDarts "article.tex" "fnv1a64:e2c642181b2fe878" with GapWalkDarts.vocabulary
