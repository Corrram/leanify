import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coinvariants by a normal subgroup.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalCoinvariants/article.tex --lean tests/GapNormalCoinvariants/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalCoinvariants.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalCoinvariants "article.tex" "fnv1a64:17d1ff012aa9e9f8" with GapNormalCoinvariants.vocabulary
