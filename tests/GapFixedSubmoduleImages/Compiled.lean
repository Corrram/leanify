import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Submodule images and preimages.
Regenerate the pin with

    lake exe leanify prepare tests/GapFixedSubmoduleImages/article.tex --lean tests/GapFixedSubmoduleImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFixedSubmoduleImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFixedSubmoduleImages "article.tex" "fnv1a64:a3d3869d5201d2dc" with GapFixedSubmoduleImages.vocabulary
