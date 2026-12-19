import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal arrows for parallel families.
Regenerate the pin with

    lake exe leanify prepare tests/GapParallelFamilyUniversalMaps/article.tex --lean tests/GapParallelFamilyUniversalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParallelFamilyUniversalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParallelFamilyUniversalMaps "article.tex" "fnv1a64:da84ff7743ea4480" with GapParallelFamilyUniversalMaps.vocabulary
