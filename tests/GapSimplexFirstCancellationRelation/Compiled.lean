import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first cancellation identity for a functor from the presented simplex category.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplexFirstCancellationRelation/article.tex --lean tests/GapSimplexFirstCancellationRelation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplexFirstCancellationRelation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplexFirstCancellationRelation "article.tex" "fnv1a64:1ce7c83cd147d6ad" with GapSimplexFirstCancellationRelation.vocabulary
