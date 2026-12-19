import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Both endpoints of a selected arrow belong to a cardinal bounded diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallDiagramEndpoints/article.tex --lean tests/GapSmallDiagramEndpoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallDiagramEndpoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallDiagramEndpoints "article.tex" "fnv1a64:462e77398e98c964" with GapSmallDiagramEndpoints.vocabulary
