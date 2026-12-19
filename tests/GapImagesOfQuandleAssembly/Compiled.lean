import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfQuandleAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfQuandleAssembly/article.tex --lean tests/GapImagesOfQuandleAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfQuandleAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfQuandleAssembly "article.tex" "fnv1a64:ec19c6d3cda8b647" with GapImagesOfQuandleAssembly.vocabulary
