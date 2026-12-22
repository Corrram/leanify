import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The second cancellation identity for a functor from the presented simplex category.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplexSecondCancellationRelation/article.tex --lean tests/GapSimplexSecondCancellationRelation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplexSecondCancellationRelation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplexSecondCancellationRelation "article.tex" "fnv1a64:3437c5cb5a3242e3" with GapSimplexSecondCancellationRelation.vocabulary
