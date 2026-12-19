import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order preserving inclusions.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedSubringPoints/article.tex --lean tests/GapOrderedSubringPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedSubringPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedSubringPoints "article.tex" "fnv1a64:98a68b973ce86e53" with GapOrderedSubringPoints.vocabulary
