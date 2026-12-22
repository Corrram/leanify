import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting subobjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubobjectTransportComparisons/article.tex --lean tests/GapSubobjectTransportComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubobjectTransportComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubobjectTransportComparisons "article.tex" "fnv1a64:5135c74bf4617f92" with GapSubobjectTransportComparisons.vocabulary
