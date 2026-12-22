import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quasiregular elements and unitization.
Regenerate the pin with

    lake exe leanify prepare tests/GapScalarOneUnits/article.tex --lean tests/GapScalarOneUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapScalarOneUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapScalarOneUnits "article.tex" "fnv1a64:9374f79980e9db97" with GapScalarOneUnits.vocabulary
