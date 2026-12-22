import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linearizing an action on a set.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionLinearization/article.tex --lean tests/GapActionLinearization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionLinearization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionLinearization "article.tex" "fnv1a64:6e41a772d790364f" with GapActionLinearization.vocabulary
