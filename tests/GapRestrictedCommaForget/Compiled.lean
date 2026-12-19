import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonals of restricted comma squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaForget/article.tex --lean tests/GapRestrictedCommaForget/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaForget.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaForget "article.tex" "fnv1a64:faf36a703b2830de" with GapRestrictedCommaForget.vocabulary
