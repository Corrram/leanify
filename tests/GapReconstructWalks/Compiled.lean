import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reconstruction from chains in a graph.
Regenerate the pin with

    lake exe leanify prepare tests/GapReconstructWalks/article.tex --lean tests/GapReconstructWalks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReconstructWalks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReconstructWalks "article.tex" "fnv1a64:793c13ed360db4e4" with GapReconstructWalks.vocabulary
