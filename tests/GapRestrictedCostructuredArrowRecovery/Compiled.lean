import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of a restricted costructured morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCostructuredArrowRecovery/article.tex --lean tests/GapRestrictedCostructuredArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCostructuredArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCostructuredArrowRecovery "article.tex" "fnv1a64:05af63952ba90488" with GapRestrictedCostructuredArrowRecovery.vocabulary
