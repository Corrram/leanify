import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 4): arrows from a functor to an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD50/article.tex --lean tests/GapCatJD50/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD50.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD50 "article.tex" "fnv1a64:c65f98369f5f6989" with GapCatJD50.vocabulary
