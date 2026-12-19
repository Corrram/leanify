import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a terminal comma equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalCommaArrows/article.tex --lean tests/GapTerminalCommaArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalCommaArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalCommaArrows "article.tex" "fnv1a64:4ba63b79d427dd9c" with GapTerminalCommaArrows.vocabulary
