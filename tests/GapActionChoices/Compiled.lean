import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions on a fixed set.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionChoices/article.tex --lean tests/GapActionChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionChoices "article.tex" "fnv1a64:c93e68b059b946a2" with GapActionChoices.vocabulary
