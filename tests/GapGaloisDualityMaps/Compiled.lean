import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Duality of insertions and coinsertions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisDualityMaps/article.tex --lean tests/GapGaloisDualityMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisDualityMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisDualityMaps "article.tex" "fnv1a64:7ca744bc5c8aeba9" with GapGaloisDualityMaps.vocabulary
