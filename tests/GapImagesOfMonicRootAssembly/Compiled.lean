import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfMonicRootAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfMonicRootAssembly/article.tex --lean tests/GapImagesOfMonicRootAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfMonicRootAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfMonicRootAssembly "article.tex" "fnv1a64:00f468468f6acb1f" with GapImagesOfMonicRootAssembly.vocabulary
