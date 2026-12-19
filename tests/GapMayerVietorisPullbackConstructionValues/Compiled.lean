import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The square underlying the Mayer Vietoris covering pullback construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapMayerVietorisPullbackConstructionValues/article.tex --lean tests/GapMayerVietorisPullbackConstructionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMayerVietorisPullbackConstructionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMayerVietorisPullbackConstructionValues "article.tex" "fnv1a64:54b05d38c492582d" with GapMayerVietorisPullbackConstructionValues.vocabulary
