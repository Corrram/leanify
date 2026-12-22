import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 2): kernels, images and preimages of subgroupoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD30/article.tex --lean tests/GapCatJD30/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD30.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD30 "article.tex" "fnv1a64:de70bbf04f380d5a" with GapCatJD30.vocabulary
