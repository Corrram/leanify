import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying composite of differential object morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialObjectUnderlyingCompositeMaps/article.tex --lean tests/GapDifferentialObjectUnderlyingCompositeMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialObjectUnderlyingCompositeMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialObjectUnderlyingCompositeMaps "article.tex" "fnv1a64:20ca28d39e0f0fcf" with GapDifferentialObjectUnderlyingCompositeMaps.vocabulary
