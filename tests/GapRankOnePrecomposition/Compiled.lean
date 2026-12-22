import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Precomposition of rank one presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapRankOnePrecomposition/article.tex --lean tests/GapRankOnePrecomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRankOnePrecomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRankOnePrecomposition "article.tex" "fnv1a64:4d4cd0f3f565bf61" with GapRankOnePrecomposition.vocabulary
