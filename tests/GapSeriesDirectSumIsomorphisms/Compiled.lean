import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite sums and the direct sum of coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapSeriesDirectSumIsomorphisms/article.tex --lean tests/GapSeriesDirectSumIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSeriesDirectSumIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSeriesDirectSumIsomorphisms "article.tex" "fnv1a64:db535d58b716404c" with GapSeriesDirectSumIsomorphisms.vocabulary
