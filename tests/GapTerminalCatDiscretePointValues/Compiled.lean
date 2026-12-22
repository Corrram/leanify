import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical isomorphism from a terminal category to a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalCatDiscretePointValues/article.tex --lean tests/GapTerminalCatDiscretePointValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalCatDiscretePointValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalCatDiscretePointValues "article.tex" "fnv1a64:b6c4d2c39ec219f0" with GapTerminalCatDiscretePointValues.vocabulary
