import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Base change in a slice.
Regenerate the pin with

    lake exe leanify prepare tests/GapSlicePullbacks/article.tex --lean tests/GapSlicePullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSlicePullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSlicePullbacks "article.tex" "fnv1a64:ea0cfc34da0eff31" with GapSlicePullbacks.vocabulary
