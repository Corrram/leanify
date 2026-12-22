import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison between right Kan extensions of isomorphic diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanUniqueIsoLiftValues/article.tex --lean tests/GapRightKanUniqueIsoLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanUniqueIsoLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanUniqueIsoLiftValues "article.tex" "fnv1a64:f7cfd5db3fa2f5d8" with GapRightKanUniqueIsoLiftValues.vocabulary
