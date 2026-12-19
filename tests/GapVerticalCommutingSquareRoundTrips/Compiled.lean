import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverting the vertical equivalences of a commuting square twice.
Regenerate the pin with

    lake exe leanify prepare tests/GapVerticalCommutingSquareRoundTrips/article.tex --lean tests/GapVerticalCommutingSquareRoundTrips/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVerticalCommutingSquareRoundTrips.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVerticalCommutingSquareRoundTrips "article.tex" "fnv1a64:d46df82f5c68006c" with GapVerticalCommutingSquareRoundTrips.vocabulary
