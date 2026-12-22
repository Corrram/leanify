import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extension by new bounds.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemilatticeExtensions/article.tex --lean tests/GapSemilatticeExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemilatticeExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemilatticeExtensions "article.tex" "fnv1a64:dccd60bee3c8bb2a" with GapSemilatticeExtensions.vocabulary
