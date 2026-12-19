import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The chosen bicone of a biproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedBiproductLegs/article.tex --lean tests/GapMarkedBiproductLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedBiproductLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedBiproductLegs "article.tex" "fnv1a64:4987260a508fe8bc" with GapMarkedBiproductLegs.vocabulary
