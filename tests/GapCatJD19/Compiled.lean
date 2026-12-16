import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 2): the Drinfeld centre.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD19/article.tex --lean tests/GapCatJD19/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD19.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD19 "article.tex" "fnv1a64:b84841633eb1cbb6" with GapCatJD19.vocabulary
