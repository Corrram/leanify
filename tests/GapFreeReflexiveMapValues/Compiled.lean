import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The free reflexive functor on a generating edge.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeReflexiveMapValues/article.tex --lean tests/GapFreeReflexiveMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeReflexiveMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeReflexiveMapValues "article.tex" "fnv1a64:8b73724cb7c86384" with GapFreeReflexiveMapValues.vocabulary
