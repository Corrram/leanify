import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying map of a monic slice lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoOverLiftComponents/article.tex --lean tests/GapMonoOverLiftComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoOverLiftComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoOverLiftComponents "article.tex" "fnv1a64:7c2d3011088598f8" with GapMonoOverLiftComponents.vocabulary
