import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of a diagonal filler.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiagonalFillers/article.tex --lean tests/GapDiagonalFillers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiagonalFillers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiagonalFillers "article.tex" "fnv1a64:2faaa1a382b897d4" with GapDiagonalFillers.vocabulary
