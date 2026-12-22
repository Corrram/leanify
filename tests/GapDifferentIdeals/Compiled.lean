import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The different and trace duality.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentIdeals/article.tex --lean tests/GapDifferentIdeals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentIdeals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentIdeals "article.tex" "fnv1a64:654ab8357b7fa134" with GapDifferentIdeals.vocabulary
