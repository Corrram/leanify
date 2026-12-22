import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfFixedGraph.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfFixedGraph/article.tex --lean tests/GapImagesOfFixedGraph/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfFixedGraph.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfFixedGraph "article.tex" "fnv1a64:7b407f5f13737682" with GapImagesOfFixedGraph.vocabulary
