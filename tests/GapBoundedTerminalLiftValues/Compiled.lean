import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The chosen terminal lift in a bounded diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundedTerminalLiftValues/article.tex --lean tests/GapBoundedTerminalLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundedTerminalLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundedTerminalLiftValues "article.tex" "fnv1a64:a3139aa5678c09f7" with GapBoundedTerminalLiftValues.vocabulary
