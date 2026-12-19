import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfHomologyMapAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfHomologyMapAssembly/article.tex --lean tests/GapImagesOfHomologyMapAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfHomologyMapAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfHomologyMapAssembly "article.tex" "fnv1a64:0d29dc76e50e3a16" with GapImagesOfHomologyMapAssembly.vocabulary
