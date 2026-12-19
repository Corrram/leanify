import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSylowAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSylowAssembly/article.tex --lean tests/GapImagesOfSylowAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSylowAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSylowAssembly "article.tex" "fnv1a64:2c4aeffc2cfbc88d" with GapImagesOfSylowAssembly.vocabulary
