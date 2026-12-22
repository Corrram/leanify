import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The coaugmentation square of a lifted morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectionResolutionSquares/article.tex --lean tests/GapInjectionResolutionSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectionResolutionSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectionResolutionSquares "article.tex" "fnv1a64:50ffa5ec26a025b1" with GapInjectionResolutionSquares.vocabulary
