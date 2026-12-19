import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfActionDistribution.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfActionDistribution/article.tex --lean tests/GapImagesOfActionDistribution/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfActionDistribution.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfActionDistribution "article.tex" "fnv1a64:9505bef2ef75bf22" with GapImagesOfActionDistribution.vocabulary
