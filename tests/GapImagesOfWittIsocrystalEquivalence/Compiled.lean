import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfWittIsocrystalEquivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfWittIsocrystalEquivalence/article.tex --lean tests/GapImagesOfWittIsocrystalEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfWittIsocrystalEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfWittIsocrystalEquivalence "article.tex" "fnv1a64:7ae4b9cc69cea0cd" with GapImagesOfWittIsocrystalEquivalence.vocabulary
