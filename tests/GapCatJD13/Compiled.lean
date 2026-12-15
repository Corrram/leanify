import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 1): commutative monoid objects and commutative group objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD13/article.tex --lean tests/GapCatJD13/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD13.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD13 "article.tex" "fnv1a64:730c3aedf88966a7" with GapCatJD13.vocabulary
