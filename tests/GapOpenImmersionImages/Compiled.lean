import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Open immersions and their images.
Regenerate the pin with

    lake exe leanify prepare tests/GapOpenImmersionImages/article.tex --lean tests/GapOpenImmersionImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOpenImmersionImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOpenImmersionImages "article.tex" "fnv1a64:453d5da9daaa0a89" with GapOpenImmersionImages.vocabulary
