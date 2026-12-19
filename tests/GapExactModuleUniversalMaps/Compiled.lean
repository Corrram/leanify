import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exact pairs of module maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactModuleUniversalMaps/article.tex --lean tests/GapExactModuleUniversalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactModuleUniversalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactModuleUniversalMaps "article.tex" "fnv1a64:c4c680fc4999b7f4" with GapExactModuleUniversalMaps.vocabulary
