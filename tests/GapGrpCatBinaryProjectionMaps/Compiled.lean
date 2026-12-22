import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Binary products of groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrpCatBinaryProjectionMaps/article.tex --lean tests/GapGrpCatBinaryProjectionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrpCatBinaryProjectionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrpCatBinaryProjectionMaps "article.tex" "fnv1a64:ced4ee44254a7897" with GapGrpCatBinaryProjectionMaps.vocabulary
