import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subobject orders.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubobjectOrderComparisons/article.tex --lean tests/GapSubobjectOrderComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubobjectOrderComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubobjectOrderComparisons "article.tex" "fnv1a64:2cc1aff29084f2f9" with GapSubobjectOrderComparisons.vocabulary
