import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A scalar can move between factors of a composite in a linear category.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearArrowBalance/article.tex --lean tests/GapLinearArrowBalance/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearArrowBalance.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearArrowBalance "article.tex" "fnv1a64:63c51ce4aca2a1c6" with GapLinearArrowBalance.vocabulary
