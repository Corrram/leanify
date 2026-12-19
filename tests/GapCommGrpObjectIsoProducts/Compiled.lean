import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an internal commutative group from an isomorphic object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommGrpObjectIsoProducts/article.tex --lean tests/GapCommGrpObjectIsoProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommGrpObjectIsoProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommGrpObjectIsoProducts "article.tex" "fnv1a64:6d65fb3e7caaa488" with GapCommGrpObjectIsoProducts.vocabulary
