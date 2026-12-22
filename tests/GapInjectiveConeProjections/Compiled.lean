import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection in the injective factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveConeProjections/article.tex --lean tests/GapInjectiveConeProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveConeProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveConeProjections "article.tex" "fnv1a64:5c5ca513e65f5a6d" with GapInjectiveConeProjections.vocabulary
