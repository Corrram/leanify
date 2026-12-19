import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfHeterogeneousTranslationAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfHeterogeneousTranslationAssembly/article.tex --lean tests/GapImagesOfHeterogeneousTranslationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfHeterogeneousTranslationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfHeterogeneousTranslationAssembly "article.tex" "fnv1a64:9aef7371cbcd71c3" with GapImagesOfHeterogeneousTranslationAssembly.vocabulary
