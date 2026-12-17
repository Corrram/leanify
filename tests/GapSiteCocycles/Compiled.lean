import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cochains of a presheaf of groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapSiteCocycles/article.tex --lean tests/GapSiteCocycles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSiteCocycles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSiteCocycles "article.tex" "fnv1a64:0449ae04a852b045" with GapSiteCocycles.vocabulary
