import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of composite adjoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompositeAdjointComparisons/article.tex --lean tests/GapCompositeAdjointComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompositeAdjointComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompositeAdjointComparisons "article.tex" "fnv1a64:86c27a6f06b12d6a" with GapCompositeAdjointComparisons.vocabulary
