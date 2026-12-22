import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting and transporting continuous actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousActionChanges/article.tex --lean tests/GapContinuousActionChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousActionChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousActionChanges "article.tex" "fnv1a64:a3e701e3876e938d" with GapContinuousActionChanges.vocabulary
