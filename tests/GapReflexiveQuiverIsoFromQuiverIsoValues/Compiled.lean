import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the isomorphism induced by an identity preserving quiver isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflexiveQuiverIsoFromQuiverIsoValues/article.tex --lean tests/GapReflexiveQuiverIsoFromQuiverIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflexiveQuiverIsoFromQuiverIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflexiveQuiverIsoFromQuiverIsoValues "article.tex" "fnv1a64:16e2c67fe4737bb5" with GapReflexiveQuiverIsoFromQuiverIsoValues.vocabulary
