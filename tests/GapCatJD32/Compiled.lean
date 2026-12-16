import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 2): equivalences and adjunctions between monoid objects and group objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD32/article.tex --lean tests/GapCatJD32/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD32.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD32 "article.tex" "fnv1a64:f4a9b66502ce3df4" with GapCatJD32.vocabulary
