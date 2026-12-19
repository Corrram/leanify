import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a transfinite lifting square.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransfiniteSquareRestrictionMaps/article.tex --lean tests/GapTransfiniteSquareRestrictionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransfiniteSquareRestrictionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransfiniteSquareRestrictionMaps "article.tex" "fnv1a64:60b11d4192325628" with GapTransfiniteSquareRestrictionMaps.vocabulary
