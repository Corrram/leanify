import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units of a valuation ring and its residue field.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuationUnitCorrespondences/article.tex --lean tests/GapValuationUnitCorrespondences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuationUnitCorrespondences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuationUnitCorrespondences "article.tex" "fnv1a64:4c0dceb402c0992b" with GapValuationUnitCorrespondences.vocabulary
