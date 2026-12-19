import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Heads of simple continued fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimpleFractionHeads/article.tex --lean tests/GapSimpleFractionHeads/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimpleFractionHeads.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimpleFractionHeads "article.tex" "fnv1a64:0edc4e9e65c6ea91" with GapSimpleFractionHeads.vocabulary
