import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying functor of a pointwise monoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonPointwiseCarriers/article.tex --lean tests/GapMonPointwiseCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonPointwiseCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonPointwiseCarriers "article.tex" "fnv1a64:29f8e745b264e755" with GapMonPointwiseCarriers.vocabulary
