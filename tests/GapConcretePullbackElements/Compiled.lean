import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a compatible pair from a concrete pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcretePullbackElements/article.tex --lean tests/GapConcretePullbackElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcretePullbackElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcretePullbackElements "article.tex" "fnv1a64:5e5d983b9e85c436" with GapConcretePullbackElements.vocabulary
