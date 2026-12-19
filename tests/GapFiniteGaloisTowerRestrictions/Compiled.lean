import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction in the Galois system.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteGaloisTowerRestrictions/article.tex --lean tests/GapFiniteGaloisTowerRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteGaloisTowerRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteGaloisTowerRestrictions "article.tex" "fnv1a64:ac3ec52f0ae55b4c" with GapFiniteGaloisTowerRestrictions.vocabulary
