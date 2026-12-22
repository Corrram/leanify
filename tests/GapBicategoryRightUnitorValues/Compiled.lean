import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right unitor in the category of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryRightUnitorValues/article.tex --lean tests/GapBicategoryRightUnitorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryRightUnitorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryRightUnitorValues "article.tex" "fnv1a64:e846152857efaf66" with GapBicategoryRightUnitorValues.vocabulary
