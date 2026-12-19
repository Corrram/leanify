import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting finite enumerations.
Regenerate the pin with

    lake exe leanify prepare tests/GapForgettingOrderEnumerations/article.tex --lean tests/GapForgettingOrderEnumerations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapForgettingOrderEnumerations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapForgettingOrderEnumerations "article.tex" "fnv1a64:966a8d676899dfed" with GapForgettingOrderEnumerations.vocabulary
