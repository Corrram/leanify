import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Currying and transport over dependent sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapDependentFunctions/article.tex --lean tests/GapDependentFunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDependentFunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDependentFunctions "article.tex" "fnv1a64:2c86f9c2a0b4432d" with GapDependentFunctions.vocabulary
