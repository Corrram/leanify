import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a doubly whiskered square.
Regenerate the pin with

    lake exe leanify prepare tests/GapCospanDoubleWhiskering/article.tex --lean tests/GapCospanDoubleWhiskering/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCospanDoubleWhiskering.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCospanDoubleWhiskering "article.tex" "fnv1a64:346c2ee4797ebed8" with GapCospanDoubleWhiskering.vocabulary
