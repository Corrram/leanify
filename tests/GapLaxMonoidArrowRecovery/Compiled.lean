import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functorial recovery of monoid morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxMonoidArrowRecovery/article.tex --lean tests/GapLaxMonoidArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxMonoidArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxMonoidArrowRecovery "article.tex" "fnv1a64:9ee8d106f07a671a" with GapLaxMonoidArrowRecovery.vocabulary
