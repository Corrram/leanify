import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Limits of additive monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddMonCatCompatibleFamilies/article.tex --lean tests/GapAddMonCatCompatibleFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddMonCatCompatibleFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddMonCatCompatibleFamilies "article.tex" "fnv1a64:764d25191da0c1b3" with GapAddMonCatCompatibleFamilies.vocabulary
