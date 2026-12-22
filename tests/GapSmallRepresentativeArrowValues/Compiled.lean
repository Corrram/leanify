import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrow equivalence on a set of representatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallRepresentativeArrowValues/article.tex --lean tests/GapSmallRepresentativeArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallRepresentativeArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallRepresentativeArrowValues "article.tex" "fnv1a64:ff7255f1e0e3b9de" with GapSmallRepresentativeArrowValues.vocabulary
