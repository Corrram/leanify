import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Acting on squares by the image functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorialImageSquares/article.tex --lean tests/GapFunctorialImageSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorialImageSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorialImageSquares "article.tex" "fnv1a64:6ff875a640e6c1e3" with GapFunctorialImageSquares.vocabulary
