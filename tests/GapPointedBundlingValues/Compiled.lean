import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointedBundlingValues/article.tex --lean tests/GapPointedBundlingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointedBundlingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointedBundlingValues "article.tex" "fnv1a64:af095fcb24d1030c" with GapPointedBundlingValues.vocabulary
