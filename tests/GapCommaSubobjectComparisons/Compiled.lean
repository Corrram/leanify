import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subobjects and quotients in comma categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaSubobjectComparisons/article.tex --lean tests/GapCommaSubobjectComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaSubobjectComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaSubobjectComparisons "article.tex" "fnv1a64:de8b0f5ad0c04c54" with GapCommaSubobjectComparisons.vocabulary
