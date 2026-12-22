import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an ideal sheaf from affine data.
Regenerate the pin with

    lake exe leanify prepare tests/GapRecoveringIdealSheaves/article.tex --lean tests/GapRecoveringIdealSheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRecoveringIdealSheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRecoveringIdealSheaves "article.tex" "fnv1a64:bf4c6b2cb51e2216" with GapRecoveringIdealSheaves.vocabulary
