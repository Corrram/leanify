import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring cones of monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonCatConeFactoring/article.tex --lean tests/GapMonCatConeFactoring/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonCatConeFactoring.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonCatConeFactoring "article.tex" "fnv1a64:91c866954503627b" with GapMonCatConeFactoring.vocabulary
