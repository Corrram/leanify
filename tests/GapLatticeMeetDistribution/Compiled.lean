import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Distributivity of meet over binary joins.
Regenerate the pin with

    lake exe leanify prepare tests/GapLatticeMeetDistribution/article.tex --lean tests/GapLatticeMeetDistribution/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLatticeMeetDistribution.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLatticeMeetDistribution "article.tex" "fnv1a64:61a45073b010c4b4" with GapLatticeMeetDistribution.vocabulary
