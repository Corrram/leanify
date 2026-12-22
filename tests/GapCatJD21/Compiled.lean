import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 2): discrete categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD21/article.tex --lean tests/GapCatJD21/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD21.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD21 "article.tex" "fnv1a64:b1b85ce734c0863b" with GapCatJD21.vocabulary
