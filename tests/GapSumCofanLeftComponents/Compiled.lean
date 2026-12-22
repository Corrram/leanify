import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a left injection after grouping a coproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumCofanLeftComponents/article.tex --lean tests/GapSumCofanLeftComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumCofanLeftComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumCofanLeftComponents "article.tex" "fnv1a64:f92f2cf38a2fb2ba" with GapSumCofanLeftComponents.vocabulary
