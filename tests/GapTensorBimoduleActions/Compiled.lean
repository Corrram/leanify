import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions on the relative tensor product of bimodules.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorBimoduleActions/article.tex --lean tests/GapTensorBimoduleActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorBimoduleActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorBimoduleActions "article.tex" "fnv1a64:d57edaa3cd860a13" with GapTensorBimoduleActions.vocabulary
