import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under the free pointed adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreePointedForgetfulAdjunctionValues/article.tex --lean tests/GapFreePointedForgetfulAdjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreePointedForgetfulAdjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreePointedForgetfulAdjunctionValues "article.tex" "fnv1a64:2d5fcbd7922d7ff5" with GapFreePointedForgetfulAdjunctionValues.vocabulary
