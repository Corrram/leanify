import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction of a family of simplices from their spines.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplicialSpineReconstruction/article.tex --lean tests/GapSimplicialSpineReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplicialSpineReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplicialSpineReconstruction "article.tex" "fnv1a64:cc7d3da96c9904fc" with GapSimplicialSpineReconstruction.vocabulary
