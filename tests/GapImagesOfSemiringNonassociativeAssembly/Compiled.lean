import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSemiringNonassociativeAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSemiringNonassociativeAssembly/article.tex --lean tests/GapImagesOfSemiringNonassociativeAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSemiringNonassociativeAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSemiringNonassociativeAssembly "article.tex" "fnv1a64:d271f21989c56ed1" with GapImagesOfSemiringNonassociativeAssembly.vocabulary
