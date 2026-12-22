import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strict initial and terminal objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictExtremalArrows/article.tex --lean tests/GapStrictExtremalArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictExtremalArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictExtremalArrows "article.tex" "fnv1a64:28dfd5247c4a829e" with GapStrictExtremalArrows.vocabulary
