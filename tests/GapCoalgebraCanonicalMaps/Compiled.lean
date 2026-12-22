import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coalgebra units and quotient maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraCanonicalMaps/article.tex --lean tests/GapCoalgebraCanonicalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraCanonicalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraCanonicalMaps "article.tex" "fnv1a64:35c477f02f0b643b" with GapCoalgebraCanonicalMaps.vocabulary
