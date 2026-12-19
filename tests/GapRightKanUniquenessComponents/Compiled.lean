import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of the canonical comparison of two right Kan extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanUniquenessComponents/article.tex --lean tests/GapRightKanUniquenessComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanUniquenessComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanUniquenessComponents "article.tex" "fnv1a64:814c88beb4e7033e" with GapRightKanUniquenessComponents.vocabulary
