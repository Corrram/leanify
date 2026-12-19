import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity maps of first order structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapFirstOrderIdentityMaps/article.tex --lean tests/GapFirstOrderIdentityMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFirstOrderIdentityMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFirstOrderIdentityMaps "article.tex" "fnv1a64:09f04da47a386779" with GapFirstOrderIdentityMaps.vocabulary
