import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an internal additive group from an isomorphic object.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddGrpObjectIsoProducts/article.tex --lean tests/GapAddGrpObjectIsoProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddGrpObjectIsoProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddGrpObjectIsoProducts "article.tex" "fnv1a64:95b44ee8285c7c8e" with GapAddGrpObjectIsoProducts.vocabulary
