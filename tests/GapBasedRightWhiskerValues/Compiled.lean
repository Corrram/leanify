import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying transformation of right whiskering over a base.
Regenerate the pin with

    lake exe leanify prepare tests/GapBasedRightWhiskerValues/article.tex --lean tests/GapBasedRightWhiskerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBasedRightWhiskerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBasedRightWhiskerValues "article.tex" "fnv1a64:0d2d683d88b6c80b" with GapBasedRightWhiskerValues.vocabulary
