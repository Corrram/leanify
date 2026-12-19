import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse unit of the join costructured arrow equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightJoinProjectionEquivalences/article.tex --lean tests/GapRightJoinProjectionEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightJoinProjectionEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightJoinProjectionEquivalences "article.tex" "fnv1a64:8b984e815361d7ab" with GapRightJoinProjectionEquivalences.vocabulary
