import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying function of an arrow of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapRebundlingSetArrows/article.tex --lean tests/GapRebundlingSetArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRebundlingSetArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRebundlingSetArrows "article.tex" "fnv1a64:5a80cf8a06d54813" with GapRebundlingSetArrows.vocabulary
