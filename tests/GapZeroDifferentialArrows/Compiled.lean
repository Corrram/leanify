import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology for vanishing differentials.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroDifferentialArrows/article.tex --lean tests/GapZeroDifferentialArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroDifferentialArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroDifferentialArrows "article.tex" "fnv1a64:68e6e29734f71986" with GapZeroDifferentialArrows.vocabulary
