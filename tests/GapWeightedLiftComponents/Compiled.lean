import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of a weighted limit lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeightedLiftComponents/article.tex --lean tests/GapWeightedLiftComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeightedLiftComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeightedLiftComponents "article.tex" "fnv1a64:514fd7f86dd4e847" with GapWeightedLiftComponents.vocabulary
