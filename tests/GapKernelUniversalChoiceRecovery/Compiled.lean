import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a specified kernel lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelUniversalChoiceRecovery/article.tex --lean tests/GapKernelUniversalChoiceRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelUniversalChoiceRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelUniversalChoiceRecovery "article.tex" "fnv1a64:7073e2020eca8844" with GapKernelUniversalChoiceRecovery.vocabulary
