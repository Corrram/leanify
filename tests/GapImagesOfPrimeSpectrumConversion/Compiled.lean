import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPrimeSpectrumConversion.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPrimeSpectrumConversion/article.tex --lean tests/GapImagesOfPrimeSpectrumConversion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPrimeSpectrumConversion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPrimeSpectrumConversion "article.tex" "fnv1a64:7beb4e5bd5b23853" with GapImagesOfPrimeSpectrumConversion.vocabulary
