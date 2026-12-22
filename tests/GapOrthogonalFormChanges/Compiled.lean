import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changes of orthogonal form.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrthogonalFormChanges/article.tex --lean tests/GapOrthogonalFormChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrthogonalFormChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrthogonalFormChanges "article.tex" "fnv1a64:360f0e9c73045408" with GapOrthogonalFormChanges.vocabulary
