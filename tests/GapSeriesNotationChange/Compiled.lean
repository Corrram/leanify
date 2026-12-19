import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the notation in a monoid algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapSeriesNotationChange/article.tex --lean tests/GapSeriesNotationChange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSeriesNotationChange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSeriesNotationChange "article.tex" "fnv1a64:20c95661b51dc89a" with GapSeriesNotationChange.vocabulary
