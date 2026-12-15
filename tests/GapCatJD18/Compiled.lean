import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 1): actions, subgroupoids and fibre functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD18/article.tex --lean tests/GapCatJD18/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD18.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD18 "article.tex" "fnv1a64:573db201b6494160" with GapCatJD18.vocabulary
