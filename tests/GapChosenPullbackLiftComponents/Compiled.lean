import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of lifts to chosen pullbacks.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenPullbackLiftComponents/article.tex --lean tests/GapChosenPullbackLiftComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenPullbackLiftComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenPullbackLiftComponents "article.tex" "fnv1a64:c9d4f57a6165ad4d" with GapChosenPullbackLiftComponents.vocabulary
