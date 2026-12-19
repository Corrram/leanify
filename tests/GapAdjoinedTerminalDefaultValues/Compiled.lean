import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The distinguished object after adjoining a terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjoinedTerminalDefaultValues/article.tex --lean tests/GapAdjoinedTerminalDefaultValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjoinedTerminalDefaultValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjoinedTerminalDefaultValues "article.tex" "fnv1a64:9d357676ebeab21d" with GapAdjoinedTerminalDefaultValues.vocabulary
