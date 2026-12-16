import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 2): the identity comonad, comonoids in cartesian categories, group objects in preadditive categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD25/article.tex --lean tests/GapCatJD25/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD25.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD25 "article.tex" "fnv1a64:5e186985de51e9bb" with GapCatJD25.vocabulary
