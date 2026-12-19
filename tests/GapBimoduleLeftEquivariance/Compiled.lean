import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of a bimodule morphism with the left action.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimoduleLeftEquivariance/article.tex --lean tests/GapBimoduleLeftEquivariance/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimoduleLeftEquivariance.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimoduleLeftEquivariance "article.tex" "fnv1a64:3c8a81efb68e51c4" with GapBimoduleLeftEquivariance.vocabulary
