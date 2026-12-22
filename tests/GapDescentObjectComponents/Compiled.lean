import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a canonical descent datum.
Regenerate the pin with

    lake exe leanify prepare tests/GapDescentObjectComponents/article.tex --lean tests/GapDescentObjectComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDescentObjectComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDescentObjectComponents "article.tex" "fnv1a64:288f9f95d0a81c51" with GapDescentObjectComponents.vocabulary
