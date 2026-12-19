import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a transformation through its range.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseRangeFactorization/article.tex --lean tests/GapPointwiseRangeFactorization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseRangeFactorization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseRangeFactorization "article.tex" "fnv1a64:f06a0a1182f58deb" with GapPointwiseRangeFactorization.vocabulary
