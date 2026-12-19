import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction maps on cycles and homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyRestrictionMaps/article.tex --lean tests/GapHomologyRestrictionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyRestrictionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyRestrictionMaps "article.tex" "fnv1a64:5964b103fcee69c1" with GapHomologyRestrictionMaps.vocabulary
