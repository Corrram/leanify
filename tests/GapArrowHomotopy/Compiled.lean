import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Symmetry of homotopy in the arrow category.
Regenerate the pin with

    lake exe leanify prepare tests/GapArrowHomotopy/article.tex --lean tests/GapArrowHomotopy/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArrowHomotopy.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArrowHomotopy "article.tex" "fnv1a64:b5ef4e244e53ab1b" with GapArrowHomotopy.vocabulary
