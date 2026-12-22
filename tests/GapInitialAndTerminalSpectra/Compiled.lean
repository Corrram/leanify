import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Initial and terminal schemes.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialAndTerminalSpectra/article.tex --lean tests/GapInitialAndTerminalSpectra/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialAndTerminalSpectra.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialAndTerminalSpectra "article.tex" "fnv1a64:b2bb2c428cd426d5" with GapInitialAndTerminalSpectra.vocabulary
