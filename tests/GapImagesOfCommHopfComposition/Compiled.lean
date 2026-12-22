import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommHopfComposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommHopfComposition/article.tex --lean tests/GapImagesOfCommHopfComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommHopfComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommHopfComposition "article.tex" "fnv1a64:503ab5d0f1d6488b" with GapImagesOfCommHopfComposition.vocabulary
