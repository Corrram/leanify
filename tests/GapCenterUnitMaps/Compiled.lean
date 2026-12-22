import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units in the center and inverses in submonoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapCenterUnitMaps/article.tex --lean tests/GapCenterUnitMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCenterUnitMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCenterUnitMaps "article.tex" "fnv1a64:011450c9a1675b42" with GapCenterUnitMaps.vocabulary
