import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Left indices under refinement.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrehypercoverIndexFunctors/article.tex --lean tests/GapPrehypercoverIndexFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrehypercoverIndexFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrehypercoverIndexFunctors "article.tex" "fnv1a64:ccde2743cec70791" with GapPrehypercoverIndexFunctors.vocabulary
