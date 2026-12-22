import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Monoidal structure from bifunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorTensorComparisons/article.tex --lean tests/GapBifunctorTensorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorTensorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorTensorComparisons "article.tex" "fnv1a64:e2a61460ce752ff1" with GapBifunctorTensorComparisons.vocabulary
