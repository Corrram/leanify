import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects and induced arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedArrows/article.tex --lean tests/GapInducedArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedArrows "article.tex" "fnv1a64:a8e98bbc4065e4f5" with GapInducedArrows.vocabulary
