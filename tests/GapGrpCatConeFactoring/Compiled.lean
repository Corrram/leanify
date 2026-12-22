import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring cones of groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrpCatConeFactoring/article.tex --lean tests/GapGrpCatConeFactoring/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrpCatConeFactoring.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrpCatConeFactoring "article.tex" "fnv1a64:133b565044431bf9" with GapGrpCatConeFactoring.vocabulary
