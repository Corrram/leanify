import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about categories (full Mathlib support, batch JD, checkpoint 4): monads and comonads on a category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatJD53/article.tex --lean tests/GapCatJD53/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatJD53.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatJD53 "article.tex" "fnv1a64:35bc81653e2815b3" with GapCatJD53.vocabulary
