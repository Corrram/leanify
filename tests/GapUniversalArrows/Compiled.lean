import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal arrows and density.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalArrows/article.tex --lean tests/GapUniversalArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalArrows "article.tex" "fnv1a64:497aad5d8e5d745f" with GapUniversalArrows.vocabulary
