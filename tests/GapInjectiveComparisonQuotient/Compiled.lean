import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Passing from the resolution comparison to the homotopy category.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveComparisonQuotient/article.tex --lean tests/GapInjectiveComparisonQuotient/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveComparisonQuotient.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveComparisonQuotient "article.tex" "fnv1a64:480261ea7e6c76c4" with GapInjectiveComparisonQuotient.vocabulary
