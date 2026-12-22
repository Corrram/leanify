import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 3): fibres and full subcategories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD43/article.tex --lean tests/GapCatJD43/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD43.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD43 "article.tex" "fnv1a64:d1c3d92f1b9ef8cc" with GapCatJD43.vocabulary
