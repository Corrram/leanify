import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components after cancelling a fully faithful functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullyFaithfulCancellationValues/article.tex --lean tests/GapFullyFaithfulCancellationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullyFaithfulCancellationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullyFaithfulCancellationValues "article.tex" "fnv1a64:4a614c573cd1ee46" with GapFullyFaithfulCancellationValues.vocabulary
