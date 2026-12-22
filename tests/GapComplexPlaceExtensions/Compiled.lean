import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extensions at complex places.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexPlaceExtensions/article.tex --lean tests/GapComplexPlaceExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexPlaceExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexPlaceExtensions "article.tex" "fnv1a64:9020ccd37262350c" with GapComplexPlaceExtensions.vocabulary
