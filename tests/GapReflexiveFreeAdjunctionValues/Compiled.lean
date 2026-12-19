import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposition under the free reflexive quiver adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflexiveFreeAdjunctionValues/article.tex --lean tests/GapReflexiveFreeAdjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflexiveFreeAdjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflexiveFreeAdjunctionValues "article.tex" "fnv1a64:5f2abb7a36e87745" with GapReflexiveFreeAdjunctionValues.vocabulary
