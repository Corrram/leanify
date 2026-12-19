import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first projection of a chosen triple pullback factors through the first double pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedPullbackProjection/article.tex --lean tests/GapIteratedPullbackProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedPullbackProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedPullbackProjection "article.tex" "fnv1a64:be779e547175b658" with GapIteratedPullbackProjection.vocabulary
