import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of the pointwise structure on a right derived functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightDerivedPointwiseUniquenessValues/article.tex --lean tests/GapRightDerivedPointwiseUniquenessValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightDerivedPointwiseUniquenessValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightDerivedPointwiseUniquenessValues "article.tex" "fnv1a64:a5b4cfd20927280c" with GapRightDerivedPointwiseUniquenessValues.vocabulary
