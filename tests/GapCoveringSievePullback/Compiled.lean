import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullback of a covering sieve along a morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoveringSievePullback/article.tex --lean tests/GapCoveringSievePullback/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoveringSievePullback.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoveringSievePullback "article.tex" "fnv1a64:f0dc6aea6bb29103" with GapCoveringSievePullback.vocabulary
