import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rebuilding commutative bialgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapBialgebraRebundleMaps/article.tex --lean tests/GapBialgebraRebundleMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBialgebraRebundleMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBialgebraRebundleMaps "article.tex" "fnv1a64:e177b34ef8ada1cd" with GapBialgebraRebundleMaps.vocabulary
