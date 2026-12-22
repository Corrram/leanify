import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of terminal structure by reflection.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalReflectionRecovery/article.tex --lean tests/GapTerminalReflectionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalReflectionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalReflectionRecovery "article.tex" "fnv1a64:f650ff2afeacf9b6" with GapTerminalReflectionRecovery.vocabulary
