import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical functor to a discrete point.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscretePointTerminalValues/article.tex --lean tests/GapDiscretePointTerminalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscretePointTerminalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscretePointTerminalValues "article.tex" "fnv1a64:8eafa50ebb827e16" with GapDiscretePointTerminalValues.vocabulary
