import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Internal monoids in sets and their underlying monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetMonoidUnitMaps/article.tex --lean tests/GapSetMonoidUnitMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetMonoidUnitMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetMonoidUnitMaps "article.tex" "fnv1a64:d9e15d01f9f1e311" with GapSetMonoidUnitMaps.vocabulary
