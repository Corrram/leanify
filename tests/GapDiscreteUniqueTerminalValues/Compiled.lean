import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The terminal comparison for a discrete category with a unique object.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteUniqueTerminalValues/article.tex --lean tests/GapDiscreteUniqueTerminalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteUniqueTerminalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteUniqueTerminalValues "article.tex" "fnv1a64:c236cceb3372480b" with GapDiscreteUniqueTerminalValues.vocabulary
