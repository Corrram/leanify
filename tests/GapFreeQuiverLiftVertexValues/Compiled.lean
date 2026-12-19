import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The free extension of a prefunctor on vertices.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeQuiverLiftVertexValues/article.tex --lean tests/GapFreeQuiverLiftVertexValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeQuiverLiftVertexValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeQuiverLiftVertexValues "article.tex" "fnv1a64:09008ffe35c857c0" with GapFreeQuiverLiftVertexValues.vocabulary
