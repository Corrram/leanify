import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstructing a finite group.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteGroupReconstruction/article.tex --lean tests/GapFiniteGroupReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteGroupReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteGroupReconstruction "article.tex" "fnv1a64:fd806038de2c0b86" with GapFiniteGroupReconstruction.vocabulary
