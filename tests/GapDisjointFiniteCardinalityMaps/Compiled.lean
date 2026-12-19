import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Disjoint finite unions.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointFiniteCardinalityMaps/article.tex --lean tests/GapDisjointFiniteCardinalityMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointFiniteCardinalityMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointFiniteCardinalityMaps "article.tex" "fnv1a64:8774bd4a75c74130" with GapDisjointFiniteCardinalityMaps.vocabulary
