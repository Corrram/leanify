import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a projective null homotopy.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveHomotopySteps/article.tex --lean tests/GapProjectiveHomotopySteps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveHomotopySteps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveHomotopySteps "article.tex" "fnv1a64:180a34dabd7d4c8c" with GapProjectiveHomotopySteps.vocabulary
