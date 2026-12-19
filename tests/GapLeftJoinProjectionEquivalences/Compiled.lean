import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse unit of the join structured arrow equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftJoinProjectionEquivalences/article.tex --lean tests/GapLeftJoinProjectionEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftJoinProjectionEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftJoinProjectionEquivalences "article.tex" "fnv1a64:94be0c84f011676d" with GapLeftJoinProjectionEquivalences.vocabulary
