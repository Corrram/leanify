import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bicone forgetful functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiconeForgetfulMaps/article.tex --lean tests/GapBiconeForgetfulMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiconeForgetfulMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiconeForgetfulMaps "article.tex" "fnv1a64:0032292800a3d472" with GapBiconeForgetfulMaps.vocabulary
