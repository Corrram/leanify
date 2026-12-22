import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying functor of a pointwise comonoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonPointwiseCarriers/article.tex --lean tests/GapComonPointwiseCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonPointwiseCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonPointwiseCarriers "article.tex" "fnv1a64:2cb5c992a95699b7" with GapComonPointwiseCarriers.vocabulary
