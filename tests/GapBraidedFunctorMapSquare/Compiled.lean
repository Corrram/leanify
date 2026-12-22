import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutation of the tensor comparison with the braiding.
Regenerate the pin with

    lake exe leanify prepare tests/GapBraidedFunctorMapSquare/article.tex --lean tests/GapBraidedFunctorMapSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBraidedFunctorMapSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBraidedFunctorMapSquare "article.tex" "fnv1a64:1cccbe6c10f7f0e3" with GapBraidedFunctorMapSquare.vocabulary
