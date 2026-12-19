import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of an isomorphism of differential objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialObjectIsoValues/article.tex --lean tests/GapDifferentialObjectIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialObjectIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialObjectIsoValues "article.tex" "fnv1a64:041e2b679ac11e71" with GapDifferentialObjectIsoValues.vocabulary
