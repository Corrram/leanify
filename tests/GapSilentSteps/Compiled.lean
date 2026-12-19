import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): One-step paths with silent moves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSilentSteps/article.tex --lean tests/GapSilentSteps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSilentSteps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSilentSteps "article.tex" "fnv1a64:47f676288a688e57" with GapSilentSteps.vocabulary
