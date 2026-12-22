import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks relative to a functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativePullbacks/article.tex --lean tests/GapRelativePullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativePullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativePullbacks "article.tex" "fnv1a64:e5c007eb70e961d9" with GapRelativePullbacks.vocabulary
