import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows and their components.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberArrows/article.tex --lean tests/GapFiberArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberArrows "article.tex" "fnv1a64:0d3efdc1dda1f833" with GapFiberArrows.vocabulary
