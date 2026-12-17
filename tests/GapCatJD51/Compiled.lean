import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 4): functors between categories of arrows from an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD51/article.tex --lean tests/GapCatJD51/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD51.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD51 "article.tex" "fnv1a64:c1d323a203441d30" with GapCatJD51.vocabulary
