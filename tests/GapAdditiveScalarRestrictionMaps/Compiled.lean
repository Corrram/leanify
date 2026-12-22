import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying arrows under additive restriction of scalars.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveScalarRestrictionMaps/article.tex --lean tests/GapAdditiveScalarRestrictionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveScalarRestrictionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveScalarRestrictionMaps "article.tex" "fnv1a64:ccf40be52001f38c" with GapAdditiveScalarRestrictionMaps.vocabulary
