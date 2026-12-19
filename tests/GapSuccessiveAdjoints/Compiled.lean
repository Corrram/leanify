import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Successively choosing adjoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapSuccessiveAdjoints/article.tex --lean tests/GapSuccessiveAdjoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSuccessiveAdjoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSuccessiveAdjoints "article.tex" "fnv1a64:fa6b97411e20da17" with GapSuccessiveAdjoints.vocabulary
