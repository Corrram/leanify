import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The preimage of a mapped arrow under a fully faithful functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullyFaithfulPreimage/article.tex --lean tests/GapFullyFaithfulPreimage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullyFaithfulPreimage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullyFaithfulPreimage "article.tex" "fnv1a64:efa40603978ea698" with GapFullyFaithfulPreimage.vocabulary
