import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The aisle at each degree is recovered from the defining classes and shifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapTruncationAisleCriterion/article.tex --lean tests/GapTruncationAisleCriterion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTruncationAisleCriterion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTruncationAisleCriterion "article.tex" "fnv1a64:45ff36e4f8498cbe" with GapTruncationAisleCriterion.vocabulary
