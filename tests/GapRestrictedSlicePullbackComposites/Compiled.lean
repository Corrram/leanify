import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection from a composite pullback in a restricted slice.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedSlicePullbackComposites/article.tex --lean tests/GapRestrictedSlicePullbackComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedSlicePullbackComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedSlicePullbackComposites "article.tex" "fnv1a64:975d962384be4e3a" with GapRestrictedSlicePullbackComposites.vocabulary
