import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first projection of a lift into a chosen pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenPullbackLiftProjection/article.tex --lean tests/GapChosenPullbackLiftProjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenPullbackLiftProjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenPullbackLiftProjection "article.tex" "fnv1a64:29b3f17ac4a79375" with GapChosenPullbackLiftProjection.vocabulary
