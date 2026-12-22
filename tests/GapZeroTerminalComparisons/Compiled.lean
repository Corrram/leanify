import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Zero objects and terminal objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroTerminalComparisons/article.tex --lean tests/GapZeroTerminalComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroTerminalComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroTerminalComparisons "article.tex" "fnv1a64:77aeab05a48b02ac" with GapZeroTerminalComparisons.vocabulary
