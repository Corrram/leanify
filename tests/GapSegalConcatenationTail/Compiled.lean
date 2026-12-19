import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Deleting the initial vertex after concatenation recovers the tail simplex.
Regenerate the pin with

    lake exe leanify prepare tests/GapSegalConcatenationTail/article.tex --lean tests/GapSegalConcatenationTail/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSegalConcatenationTail.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSegalConcatenationTail "article.tex" "fnv1a64:ad930b210f9640f1" with GapSegalConcatenationTail.vocabulary
