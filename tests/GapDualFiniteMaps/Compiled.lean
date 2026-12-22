import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order duals of finite meet preserving self maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapDualFiniteMaps/article.tex --lean tests/GapDualFiniteMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDualFiniteMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDualFiniteMaps "article.tex" "fnv1a64:eedb54ebc5ec4447" with GapDualFiniteMaps.vocabulary
