import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An arrow unchanged by the source and target idempotents.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiArrowRecovery/article.tex --lean tests/GapKaroubiArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiArrowRecovery "article.tex" "fnv1a64:da341473bc0c039d" with GapKaroubiArrowRecovery.vocabulary
