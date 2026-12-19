import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A sheaf sends Mayer-Vietoris squares to pullbacks.
Regenerate the pin with

    lake exe leanify prepare tests/GapMayerVietorisPullbacks/article.tex --lean tests/GapMayerVietorisPullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMayerVietorisPullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMayerVietorisPullbacks "article.tex" "fnv1a64:b895f82225d04a93" with GapMayerVietorisPullbacks.vocabulary
