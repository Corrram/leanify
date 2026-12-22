import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 1): the left cone, the comonad of an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD5/article.tex --lean tests/GapCatJD5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD5 "article.tex" "fnv1a64:48ea380741a630fb" with GapCatJD5.vocabulary
