import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two factors of a costructured product.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredProductRecovery/article.tex --lean tests/GapCostructuredProductRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredProductRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredProductRecovery "article.tex" "fnv1a64:886bd583e06a96f1" with GapCostructuredProductRecovery.vocabulary
