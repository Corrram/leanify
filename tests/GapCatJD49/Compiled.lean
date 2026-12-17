import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 4): arrows from an object to a functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD49/article.tex --lean tests/GapCatJD49/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD49.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD49 "article.tex" "fnv1a64:d9553faaf1a4ca0d" with GapCatJD49.vocabulary
