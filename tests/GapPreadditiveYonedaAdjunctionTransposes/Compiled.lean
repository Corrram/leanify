import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating the additive Yoneda comparison for an adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreadditiveYonedaAdjunctionTransposes/article.tex --lean tests/GapPreadditiveYonedaAdjunctionTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreadditiveYonedaAdjunctionTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreadditiveYonedaAdjunctionTransposes "article.tex" "fnv1a64:29145a5e65ab313c" with GapPreadditiveYonedaAdjunctionTransposes.vocabulary
