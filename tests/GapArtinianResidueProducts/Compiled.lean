import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Artinian rings and residue products.
Regenerate the pin with

    lake exe leanify prepare tests/GapArtinianResidueProducts/article.tex --lean tests/GapArtinianResidueProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArtinianResidueProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArtinianResidueProducts "article.tex" "fnv1a64:6bb815cba2f4d0e8" with GapArtinianResidueProducts.vocabulary
