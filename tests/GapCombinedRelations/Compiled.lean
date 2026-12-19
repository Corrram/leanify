import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Direct sums and tensors of relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapCombinedRelations/article.tex --lean tests/GapCombinedRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCombinedRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCombinedRelations "article.tex" "fnv1a64:e5fd55ad832a7c82" with GapCombinedRelations.vocabulary
