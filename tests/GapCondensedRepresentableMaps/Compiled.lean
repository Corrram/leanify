import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representable condensed sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapCondensedRepresentableMaps/article.tex --lean tests/GapCondensedRepresentableMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCondensedRepresentableMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCondensedRepresentableMaps "article.tex" "fnv1a64:e57761812839cae3" with GapCondensedRepresentableMaps.vocabulary
