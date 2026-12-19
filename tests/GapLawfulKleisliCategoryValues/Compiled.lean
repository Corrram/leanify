import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kleisli objects for a lawful monad.
Regenerate the pin with

    lake exe leanify prepare tests/GapLawfulKleisliCategoryValues/article.tex --lean tests/GapLawfulKleisliCategoryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLawfulKleisliCategoryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLawfulKleisliCategoryValues "article.tex" "fnv1a64:8cc2c4c40892fa42" with GapLawfulKleisliCategoryValues.vocabulary
