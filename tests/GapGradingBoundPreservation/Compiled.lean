import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A grading preserving both extremes sends a maximal element to a maximal grade.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradingBoundPreservation/article.tex --lean tests/GapGradingBoundPreservation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradingBoundPreservation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradingBoundPreservation "article.tex" "fnv1a64:062c7ff5aab36e03" with GapGradingBoundPreservation.vocabulary
