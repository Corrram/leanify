import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfRingNonassociativeAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfRingNonassociativeAssembly/article.tex --lean tests/GapImagesOfRingNonassociativeAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfRingNonassociativeAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfRingNonassociativeAssembly "article.tex" "fnv1a64:8f30f75d1c8b473b" with GapImagesOfRingNonassociativeAssembly.vocabulary
