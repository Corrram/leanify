import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction of a sheaf on sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaSheafReconstruction/article.tex --lean tests/GapYonedaSheafReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaSheafReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaSheafReconstruction "article.tex" "fnv1a64:e8030fd5acd5e945" with GapYonedaSheafReconstruction.vocabulary
