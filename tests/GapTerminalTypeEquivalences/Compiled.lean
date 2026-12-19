import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Terminal types.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalTypeEquivalences/article.tex --lean tests/GapTerminalTypeEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalTypeEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalTypeEquivalences "article.tex" "fnv1a64:98cdfefc41252717" with GapTerminalTypeEquivalences.vocabulary
