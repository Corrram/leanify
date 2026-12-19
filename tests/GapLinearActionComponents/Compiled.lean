import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of linearity constraints.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearActionComponents/article.tex --lean tests/GapLinearActionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearActionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearActionComponents "article.tex" "fnv1a64:41acac7f7622b0fd" with GapLinearActionComponents.vocabulary
