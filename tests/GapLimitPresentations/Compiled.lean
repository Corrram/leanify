import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Enlarging a class of objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitPresentations/article.tex --lean tests/GapLimitPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitPresentations "article.tex" "fnv1a64:46f2627708deb39c" with GapLimitPresentations.vocabulary
