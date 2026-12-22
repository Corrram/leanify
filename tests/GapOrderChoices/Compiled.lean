import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order structures on a set.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderChoices/article.tex --lean tests/GapOrderChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderChoices "article.tex" "fnv1a64:ebcac5ef657a3c7f" with GapOrderChoices.vocabulary
