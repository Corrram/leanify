import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Erasing a tape ray.
Regenerate the pin with

    lake exe leanify prepare tests/GapErasedRayData/article.tex --lean tests/GapErasedRayData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapErasedRayData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapErasedRayData "article.tex" "fnv1a64:5269b9dd30540ea0" with GapErasedRayData.vocabulary
