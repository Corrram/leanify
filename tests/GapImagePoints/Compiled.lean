import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Points in factorizations of functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagePoints/article.tex --lean tests/GapImagePoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagePoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagePoints "article.tex" "fnv1a64:262aff28607a968f" with GapImagePoints.vocabulary
