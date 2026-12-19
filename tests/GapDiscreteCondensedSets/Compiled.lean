import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Discrete objects and locally constant maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteCondensedSets/article.tex --lean tests/GapDiscreteCondensedSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteCondensedSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteCondensedSets "article.tex" "fnv1a64:cccb4ab50aa6cb82" with GapDiscreteCondensedSets.vocabulary
