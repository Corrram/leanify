import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality of the intermediate factor.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntermediateFactorizationMaps/article.tex --lean tests/GapIntermediateFactorizationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntermediateFactorizationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntermediateFactorizationMaps "article.tex" "fnv1a64:e426657dbd34c614" with GapIntermediateFactorizationMaps.vocabulary
