import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Global sections and the affine module adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineModuleUnits/article.tex --lean tests/GapAffineModuleUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineModuleUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineModuleUnits "article.tex" "fnv1a64:1ee056d937c6e166" with GapAffineModuleUnits.vocabulary
