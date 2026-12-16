import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 3): the fundamental group of a Galois category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD48/article.tex --lean tests/GapCatJD48/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD48.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD48 "article.tex" "fnv1a64:1effd5937d0504a2" with GapCatJD48.vocabulary
