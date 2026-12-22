import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The augmentation square of a lifted morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveResolutionSquares/article.tex --lean tests/GapProjectiveResolutionSquares/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveResolutionSquares.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveResolutionSquares "article.tex" "fnv1a64:a7810a9cc27af443" with GapProjectiveResolutionSquares.vocabulary
