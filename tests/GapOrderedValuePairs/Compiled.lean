import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplying the two lexicographic value inclusions.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedValuePairs/article.tex --lean tests/GapOrderedValuePairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedValuePairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedValuePairs "article.tex" "fnv1a64:0b1d20424e8b4f5c" with GapOrderedValuePairs.vocabulary
