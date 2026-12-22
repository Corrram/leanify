import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invariant subsets under actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalFixedPointStability/article.tex --lean tests/GapNormalFixedPointStability/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalFixedPointStability.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalFixedPointStability "article.tex" "fnv1a64:fec25ebba95be174" with GapNormalFixedPointStability.vocabulary
