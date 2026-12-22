import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent from a colimit of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitTypeDescent/article.tex --lean tests/GapColimitTypeDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitTypeDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitTypeDescent "article.tex" "fnv1a64:0adb8eb88dc47ba5" with GapColimitTypeDescent.vocabulary
