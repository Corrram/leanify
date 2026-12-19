import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit for set valued functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorTensorUnits/article.tex --lean tests/GapFunctorTensorUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorTensorUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorTensorUnits "article.tex" "fnv1a64:28c9b6004a1f4065" with GapFunctorTensorUnits.vocabulary
