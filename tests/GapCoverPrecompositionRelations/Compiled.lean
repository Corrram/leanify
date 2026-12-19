import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The relation induced by precomposing a covering arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverPrecompositionRelations/article.tex --lean tests/GapCoverPrecompositionRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverPrecompositionRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverPrecompositionRelations "article.tex" "fnv1a64:22251bbf7a21201a" with GapCoverPrecompositionRelations.vocabulary
