import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward map of a hypercover isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapOneHypercoverIsoValues/article.tex --lean tests/GapOneHypercoverIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOneHypercoverIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOneHypercoverIsoValues "article.tex" "fnv1a64:1dd8c75fb64f50ef" with GapOneHypercoverIsoValues.vocabulary
