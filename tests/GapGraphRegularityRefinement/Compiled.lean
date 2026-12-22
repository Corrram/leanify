import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Part sizes in the regularity increment.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphRegularityRefinement/article.tex --lean tests/GapGraphRegularityRefinement/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphRegularityRefinement.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphRegularityRefinement "article.tex" "fnv1a64:20fbeee38c9a14c6" with GapGraphRegularityRefinement.vocabulary
