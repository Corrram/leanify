import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The square underlying the Mayer Vietoris sheaf test construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapMayerVietorisSheafConstructionValues/article.tex --lean tests/GapMayerVietorisSheafConstructionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMayerVietorisSheafConstructionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMayerVietorisSheafConstructionValues "article.tex" "fnv1a64:b37ebba8232db4fd" with GapMayerVietorisSheafConstructionValues.vocabulary
