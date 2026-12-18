import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifts and projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackPresentations/article.tex --lean tests/GapPullbackPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackPresentations "article.tex" "fnv1a64:8dca863d3f50c62f" with GapPullbackPresentations.vocabulary
