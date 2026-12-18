import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows over a category.
Regenerate the pin with

    lake exe leanify prepare tests/GapElementArrows/article.tex --lean tests/GapElementArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapElementArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapElementArrows "article.tex" "fnv1a64:28a60324cb6f00b7" with GapElementArrows.vocabulary
