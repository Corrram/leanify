import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 1): functors of additive monoid objects and additive group objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD12/article.tex --lean tests/GapCatJD12/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD12.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD12 "article.tex" "fnv1a64:4ed395ab3ee9ef42" with GapCatJD12.vocabulary
