import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units and distinguished points.
Regenerate the pin with

    lake exe leanify prepare tests/GapMagmaChoices/article.tex --lean tests/GapMagmaChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMagmaChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMagmaChoices "article.tex" "fnv1a64:8137696da5de3a2f" with GapMagmaChoices.vocabulary
