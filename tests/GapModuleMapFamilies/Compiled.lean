import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear maps and their ranges.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleMapFamilies/article.tex --lean tests/GapModuleMapFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleMapFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleMapFamilies "article.tex" "fnv1a64:bc851ffb00883e93" with GapModuleMapFamilies.vocabulary
