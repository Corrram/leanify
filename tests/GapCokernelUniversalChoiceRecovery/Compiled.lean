import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a specified cokernel descent.
Regenerate the pin with

    lake exe leanify prepare tests/GapCokernelUniversalChoiceRecovery/article.tex --lean tests/GapCokernelUniversalChoiceRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCokernelUniversalChoiceRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCokernelUniversalChoiceRecovery "article.tex" "fnv1a64:62835687b508756e" with GapCokernelUniversalChoiceRecovery.vocabulary
