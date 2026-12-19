import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pasting along a subset and its complement.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparsePasting/article.tex --lean tests/GapSparsePasting/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparsePasting.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparsePasting "article.tex" "fnv1a64:07741ce691300032" with GapSparsePasting.vocabulary
