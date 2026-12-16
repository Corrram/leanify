import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 2): complements of retracts, paths in a class of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD27/article.tex --lean tests/GapCatJD27/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD27.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD27 "article.tex" "fnv1a64:3e0f93e592e53439" with GapCatJD27.vocabulary
