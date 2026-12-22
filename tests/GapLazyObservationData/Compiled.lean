import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Observations of lazy lists.
Regenerate the pin with

    lake exe leanify prepare tests/GapLazyObservationData/article.tex --lean tests/GapLazyObservationData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLazyObservationData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLazyObservationData "article.tex" "fnv1a64:f14cea56a63d5c77" with GapLazyObservationData.vocabulary
