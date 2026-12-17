import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two operations on a set.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingChoices/article.tex --lean tests/GapRingChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingChoices "article.tex" "fnv1a64:c4ff3458622d6692" with GapRingChoices.vocabulary
