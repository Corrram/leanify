import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The quotient component of the free reflexive quiver transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflexiveFreeQuotientValues/article.tex --lean tests/GapReflexiveFreeQuotientValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflexiveFreeQuotientValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflexiveFreeQuotientValues "article.tex" "fnv1a64:f3c4f7b69e43c0cc" with GapReflexiveFreeQuotientValues.vocabulary
