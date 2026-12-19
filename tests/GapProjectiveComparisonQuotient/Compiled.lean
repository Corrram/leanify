import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Passing from the projective comparison to the homotopy category.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveComparisonQuotient/article.tex --lean tests/GapProjectiveComparisonQuotient/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveComparisonQuotient.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveComparisonQuotient "article.tex" "fnv1a64:76821bcf907bf248" with GapProjectiveComparisonQuotient.vocabulary
