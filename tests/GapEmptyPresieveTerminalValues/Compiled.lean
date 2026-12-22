import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The terminal value of a presheaf satisfying empty descent.
Regenerate the pin with

    lake exe leanify prepare tests/GapEmptyPresieveTerminalValues/article.tex --lean tests/GapEmptyPresieveTerminalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEmptyPresieveTerminalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEmptyPresieveTerminalValues "article.tex" "fnv1a64:410f70d479ea39bf" with GapEmptyPresieveTerminalValues.vocabulary
