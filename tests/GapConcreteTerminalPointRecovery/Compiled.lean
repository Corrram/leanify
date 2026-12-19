import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unique point of a concrete terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcreteTerminalPointRecovery/article.tex --lean tests/GapConcreteTerminalPointRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcreteTerminalPointRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcreteTerminalPointRecovery "article.tex" "fnv1a64:dbfb7fd210c2308c" with GapConcreteTerminalPointRecovery.vocabulary
