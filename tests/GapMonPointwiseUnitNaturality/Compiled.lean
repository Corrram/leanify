import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the unit for the pointwise monoid equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonPointwiseUnitNaturality/article.tex --lean tests/GapMonPointwiseUnitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonPointwiseUnitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonPointwiseUnitNaturality "article.tex" "fnv1a64:6e83be62821204c3" with GapMonPointwiseUnitNaturality.vocabulary
