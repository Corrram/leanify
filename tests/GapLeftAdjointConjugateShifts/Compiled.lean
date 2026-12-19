import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The conjugate shift comparison on the left adjoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftAdjointConjugateShifts/article.tex --lean tests/GapLeftAdjointConjugateShifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftAdjointConjugateShifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftAdjointConjugateShifts "article.tex" "fnv1a64:ac444d587553d137" with GapLeftAdjointConjugateShifts.vocabulary
