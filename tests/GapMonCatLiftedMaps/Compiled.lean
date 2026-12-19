import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universe lifts of monoid homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonCatLiftedMaps/article.tex --lean tests/GapMonCatLiftedMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonCatLiftedMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonCatLiftedMaps "article.tex" "fnv1a64:21396f21e45aaca2" with GapMonCatLiftedMaps.vocabulary
