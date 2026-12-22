import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects as points from the terminal category.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenTerminalPoints/article.tex --lean tests/GapChosenTerminalPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenTerminalPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenTerminalPoints "article.tex" "fnv1a64:51831fc262e9277c" with GapChosenTerminalPoints.vocabulary
