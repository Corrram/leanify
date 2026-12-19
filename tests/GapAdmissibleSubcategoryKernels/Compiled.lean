import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernels of admissible morphisms in a full subcategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdmissibleSubcategoryKernels/article.tex --lean tests/GapAdmissibleSubcategoryKernels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdmissibleSubcategoryKernels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdmissibleSubcategoryKernels "article.tex" "fnv1a64:3451d75348f28921" with GapAdmissibleSubcategoryKernels.vocabulary
