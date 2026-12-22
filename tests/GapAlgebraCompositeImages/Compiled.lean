import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing algebra and semimodule maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraCompositeImages/article.tex --lean tests/GapAlgebraCompositeImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraCompositeImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraCompositeImages "article.tex" "fnv1a64:9e3e5fc811bdb61c" with GapAlgebraCompositeImages.vocabulary
