import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): maps between types, the order of a type (successor, predecessor, intervals), ideals and their radicals, and additive monoids and groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrder/article.tex --lean tests/GapOrder/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrder.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrder "article.tex" "fnv1a64:de7a1e6e2bb3367a" with GapOrder.vocabulary
