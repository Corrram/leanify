import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The classifying map of a presheaf monomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafClassifierArrows/article.tex --lean tests/GapPresheafClassifierArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafClassifierArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafClassifierArrows "article.tex" "fnv1a64:6037b3d98f941e6a" with GapPresheafClassifierArrows.vocabulary
