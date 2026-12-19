import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNormalFiniteIndexAdd.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNormalFiniteIndexAdd/article.tex --lean tests/GapImagesOfNormalFiniteIndexAdd/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNormalFiniteIndexAdd.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNormalFiniteIndexAdd "article.tex" "fnv1a64:6eec0598965e2724" with GapImagesOfNormalFiniteIndexAdd.vocabulary
