import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstructing a p-adic integer from its residues.
Regenerate the pin with

    lake exe leanify prepare tests/GapPadicReconstruction/article.tex --lean tests/GapPadicReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPadicReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPadicReconstruction "article.tex" "fnv1a64:fe392d8d2fe1fa0e" with GapPadicReconstruction.vocabulary
