import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of restriction to an affine open.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineModuleNaturality/article.tex --lean tests/GapAffineModuleNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineModuleNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineModuleNaturality "article.tex" "fnv1a64:783332e781584ee2" with GapAffineModuleNaturality.vocabulary
