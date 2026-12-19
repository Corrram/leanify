import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reduction of torsion units.
Regenerate the pin with

    lake exe leanify prepare tests/GapTorsionResidueProducts/article.tex --lean tests/GapTorsionResidueProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTorsionResidueProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTorsionResidueProducts "article.tex" "fnv1a64:1646bc1bc2a44aed" with GapTorsionResidueProducts.vocabulary
