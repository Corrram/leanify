import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions by endofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapCurriedMonoidalActionComparisons/article.tex --lean tests/GapCurriedMonoidalActionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCurriedMonoidalActionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCurriedMonoidalActionComparisons "article.tex" "fnv1a64:0861dc0a8b84ee4b" with GapCurriedMonoidalActionComparisons.vocabulary
