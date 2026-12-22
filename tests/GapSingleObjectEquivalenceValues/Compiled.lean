import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values of a monoid isomorphism as an equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleObjectEquivalenceValues/article.tex --lean tests/GapSingleObjectEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleObjectEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleObjectEquivalenceValues "article.tex" "fnv1a64:747c574e2a2606df" with GapSingleObjectEquivalenceValues.vocabulary
