import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Signs and values of floating zeros.
Regenerate the pin with

    lake exe leanify prepare tests/GapFloatingZeros/article.tex --lean tests/GapFloatingZeros/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFloatingZeros.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFloatingZeros "article.tex" "fnv1a64:8ea8f17946171e03" with GapFloatingZeros.vocabulary
