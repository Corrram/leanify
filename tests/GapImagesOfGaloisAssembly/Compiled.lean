import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGaloisAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGaloisAssembly/article.tex --lean tests/GapImagesOfGaloisAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGaloisAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGaloisAssembly "article.tex" "fnv1a64:96ef870aa1d9206f" with GapImagesOfGaloisAssembly.vocabulary
