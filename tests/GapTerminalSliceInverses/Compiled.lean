import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the terminal slice equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalSliceInverses/article.tex --lean tests/GapTerminalSliceInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalSliceInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalSliceInverses "article.tex" "fnv1a64:f94df97c741af7f2" with GapTerminalSliceInverses.vocabulary
