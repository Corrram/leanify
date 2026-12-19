import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forward maps of internal additive group isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalAdditiveGroupIsoMaps/article.tex --lean tests/GapInternalAdditiveGroupIsoMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalAdditiveGroupIsoMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalAdditiveGroupIsoMaps "article.tex" "fnv1a64:004b12a98715925b" with GapInternalAdditiveGroupIsoMaps.vocabulary
