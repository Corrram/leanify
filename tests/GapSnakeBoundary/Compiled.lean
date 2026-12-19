import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The snake lemma connecting map.
Regenerate the pin with

    lake exe leanify prepare tests/GapSnakeBoundary/article.tex --lean tests/GapSnakeBoundary/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSnakeBoundary.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSnakeBoundary "article.tex" "fnv1a64:d0d802092b474e39" with GapSnakeBoundary.vocabulary
