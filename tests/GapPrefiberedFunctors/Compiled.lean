import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cartesian lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrefiberedFunctors/article.tex --lean tests/GapPrefiberedFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrefiberedFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrefiberedFunctors "article.tex" "fnv1a64:73e15abb01044f1e" with GapPrefiberedFunctors.vocabulary
