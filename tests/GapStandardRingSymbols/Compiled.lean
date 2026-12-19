import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The symbols of the language of rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapStandardRingSymbols/article.tex --lean tests/GapStandardRingSymbols/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStandardRingSymbols.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStandardRingSymbols "article.tex" "fnv1a64:a25bdf685540758d" with GapStandardRingSymbols.vocabulary
