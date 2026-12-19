import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The monomorphism in a chosen image factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapImageFactorizationLegs/article.tex --lean tests/GapImageFactorizationLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImageFactorizationLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImageFactorizationLegs "article.tex" "fnv1a64:a1967cc7ae211fa9" with GapImageFactorizationLegs.vocabulary
