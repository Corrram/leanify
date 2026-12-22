import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfOrderedRingIsomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfOrderedRingIsomorphism/article.tex --lean tests/GapImagesOfOrderedRingIsomorphism/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfOrderedRingIsomorphism.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfOrderedRingIsomorphism "article.tex" "fnv1a64:075dc9c359f820a5" with GapImagesOfOrderedRingIsomorphism.vocabulary
