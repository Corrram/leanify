import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfBinomialAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfBinomialAssembly/article.tex --lean tests/GapImagesOfBinomialAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfBinomialAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfBinomialAssembly "article.tex" "fnv1a64:81b9faede56a65f0" with GapImagesOfBinomialAssembly.vocabulary
