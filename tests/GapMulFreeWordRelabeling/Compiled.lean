import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relabeling words in a free monoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulFreeWordRelabeling/article.tex --lean tests/GapMulFreeWordRelabeling/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulFreeWordRelabeling.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulFreeWordRelabeling "article.tex" "fnv1a64:d972b362a2b89ca4" with GapMulFreeWordRelabeling.vocabulary
