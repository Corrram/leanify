import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Right-end recursion on vectors.
Regenerate the pin with

    lake exe leanify prepare tests/GapVectorEndSums/article.tex --lean tests/GapVectorEndSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVectorEndSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVectorEndSums "article.tex" "fnv1a64:0eff2df469470e9d" with GapVectorEndSums.vocabulary
