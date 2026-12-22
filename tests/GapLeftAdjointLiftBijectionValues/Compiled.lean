import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonal fillers in the left adjoint square.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftAdjointLiftBijectionValues/article.tex --lean tests/GapLeftAdjointLiftBijectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftAdjointLiftBijectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftAdjointLiftBijectionValues "article.tex" "fnv1a64:c7b539d1d1629664" with GapLeftAdjointLiftBijectionValues.vocabulary
