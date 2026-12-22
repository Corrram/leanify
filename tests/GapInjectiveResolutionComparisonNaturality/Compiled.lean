import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the right derived homotopy comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveResolutionComparisonNaturality/article.tex --lean tests/GapInjectiveResolutionComparisonNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveResolutionComparisonNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveResolutionComparisonNaturality "article.tex" "fnv1a64:e6ac2aed472f8645" with GapInjectiveResolutionComparisonNaturality.vocabulary
