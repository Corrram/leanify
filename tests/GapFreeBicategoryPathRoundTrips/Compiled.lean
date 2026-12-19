import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normalizing an included path in the free bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeBicategoryPathRoundTrips/article.tex --lean tests/GapFreeBicategoryPathRoundTrips/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeBicategoryPathRoundTrips.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeBicategoryPathRoundTrips "article.tex" "fnv1a64:58814979f97852c4" with GapFreeBicategoryPathRoundTrips.vocabulary
