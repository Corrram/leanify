import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intermediate fields in normal extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalComposita/article.tex --lean tests/GapNormalComposita/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalComposita.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalComposita "article.tex" "fnv1a64:ac40d9c9c7bcd9cd" with GapNormalComposita.vocabulary
