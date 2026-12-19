import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of the pointwise structure on a left derived functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftDerivedPointwiseUniquenessValues/article.tex --lean tests/GapLeftDerivedPointwiseUniquenessValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftDerivedPointwiseUniquenessValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftDerivedPointwiseUniquenessValues "article.tex" "fnv1a64:8932d34959cc34b9" with GapLeftDerivedPointwiseUniquenessValues.vocabulary
