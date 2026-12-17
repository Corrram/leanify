import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorizations through covering arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapSieveFactors/article.tex --lean tests/GapSieveFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSieveFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSieveFactors "article.tex" "fnv1a64:304e4d3560c74298" with GapSieveFactors.vocabulary
