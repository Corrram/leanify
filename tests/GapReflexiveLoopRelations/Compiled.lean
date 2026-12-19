import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The defining path relation in a free reflexive category.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflexiveLoopRelations/article.tex --lean tests/GapReflexiveLoopRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflexiveLoopRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflexiveLoopRelations "article.tex" "fnv1a64:1993961375e2407b" with GapReflexiveLoopRelations.vocabulary
