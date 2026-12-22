import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Successor sections chosen from existence assumptions.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenSuccessorSectionValues/article.tex --lean tests/GapChosenSuccessorSectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenSuccessorSectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenSuccessorSectionValues "article.tex" "fnv1a64:93a54c5f422a66b8" with GapChosenSuccessorSectionValues.vocabulary
