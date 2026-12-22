import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products of bialgebra maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapBialgebraTensorSymmetry/article.tex --lean tests/GapBialgebraTensorSymmetry/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBialgebraTensorSymmetry.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBialgebraTensorSymmetry "article.tex" "fnv1a64:397e1028d31c257f" with GapBialgebraTensorSymmetry.vocabulary
