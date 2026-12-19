import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects after adjoining a terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapWithTerminalOptionRecoveries/article.tex --lean tests/GapWithTerminalOptionRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWithTerminalOptionRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWithTerminalOptionRecoveries "article.tex" "fnv1a64:d490c7eb3006bab6" with GapWithTerminalOptionRecoveries.vocabulary
