import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right component of a restricted comma identity comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaRightIdValues/article.tex --lean tests/GapRestrictedCommaRightIdValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaRightIdValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaRightIdValues "article.tex" "fnv1a64:de2aa1b92e2bef9a" with GapRestrictedCommaRightIdValues.vocabulary
