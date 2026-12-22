import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverting the horizontal equivalences of a commuting square twice.
Regenerate the pin with

    lake exe leanify prepare tests/GapHorizontalCommutingSquareRoundTrips/article.tex --lean tests/GapHorizontalCommutingSquareRoundTrips/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHorizontalCommutingSquareRoundTrips.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHorizontalCommutingSquareRoundTrips "article.tex" "fnv1a64:cea0200f8ba58d2a" with GapHorizontalCommutingSquareRoundTrips.vocabulary
