import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order duals of top preserving self maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapDualBoundMaps/article.tex --lean tests/GapDualBoundMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDualBoundMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDualBoundMaps "article.tex" "fnv1a64:a7309fbd2d235ab3" with GapDualBoundMaps.vocabulary
