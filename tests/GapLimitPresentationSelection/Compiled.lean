import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The legs of a reindexed limit presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitPresentationSelection/article.tex --lean tests/GapLimitPresentationSelection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitPresentationSelection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitPresentationSelection "article.tex" "fnv1a64:5cd74b5bf97dcd52" with GapLimitPresentationSelection.vocabulary
