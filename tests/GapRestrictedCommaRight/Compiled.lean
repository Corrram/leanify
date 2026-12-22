import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the right side of a restricted comma category.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaRight/article.tex --lean tests/GapRestrictedCommaRight/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaRight.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaRight "article.tex" "fnv1a64:2d7fbfc20bd07a18" with GapRestrictedCommaRight.vocabulary
