import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pulling back divided powers under an injection.
Regenerate the pin with

    lake exe leanify prepare tests/GapDividedPowerInjection/article.tex --lean tests/GapDividedPowerInjection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDividedPowerInjection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDividedPowerInjection "article.tex" "fnv1a64:d47361437af8e917" with GapDividedPowerInjection.vocabulary
