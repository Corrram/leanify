import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Retraction arrows in the locally discrete bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocallyDiscreteRetracts/article.tex --lean tests/GapLocallyDiscreteRetracts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocallyDiscreteRetracts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocallyDiscreteRetracts "article.tex" "fnv1a64:7b3d58833689f643" with GapLocallyDiscreteRetracts.vocabulary
