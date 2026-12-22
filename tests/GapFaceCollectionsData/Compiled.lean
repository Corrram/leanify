import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Face collections and integer polynomial functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFaceCollectionsData/article.tex --lean tests/GapFaceCollectionsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFaceCollectionsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFaceCollectionsData "article.tex" "fnv1a64:d0cf2346bd930db9" with GapFaceCollectionsData.vocabulary
