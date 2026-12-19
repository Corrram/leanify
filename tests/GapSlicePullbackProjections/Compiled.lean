import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The pullback comparison in a slice.
Regenerate the pin with

    lake exe leanify prepare tests/GapSlicePullbackProjections/article.tex --lean tests/GapSlicePullbackProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSlicePullbackProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSlicePullbackProjections "article.tex" "fnv1a64:84e51b8a08a1bbee" with GapSlicePullbackProjections.vocabulary
