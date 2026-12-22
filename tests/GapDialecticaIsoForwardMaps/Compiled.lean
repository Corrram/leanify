import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward map in a Dialectica isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapDialecticaIsoForwardMaps/article.tex --lean tests/GapDialecticaIsoForwardMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDialecticaIsoForwardMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDialecticaIsoForwardMaps "article.tex" "fnv1a64:4ef462a3709d1f8d" with GapDialecticaIsoForwardMaps.vocabulary
