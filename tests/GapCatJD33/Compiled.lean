import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 2): equivalences and adjunctions between additive monoid objects and additive group objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD33/article.tex --lean tests/GapCatJD33/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD33.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD33 "article.tex" "fnv1a64:af535a960504e091" with GapCatJD33.vocabulary
