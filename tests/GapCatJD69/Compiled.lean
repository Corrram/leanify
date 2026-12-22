import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 4): functors between categories of arrows to an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD69/article.tex --lean tests/GapCatJD69/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD69.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD69 "article.tex" "fnv1a64:465ad2646a62b1f1" with GapCatJD69.vocabulary
