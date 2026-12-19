import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images and preimages of substructures.
Regenerate the pin with

    lake exe leanify prepare tests/GapFirstOrderImages/article.tex --lean tests/GapFirstOrderImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFirstOrderImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFirstOrderImages "article.tex" "fnv1a64:28daa1a8b61bce6b" with GapFirstOrderImages.vocabulary
