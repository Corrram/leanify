import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Families of tiles.
Regenerate the pin with

    lake exe leanify prepare tests/GapTileFamilyIndexing/article.tex --lean tests/GapTileFamilyIndexing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTileFamilyIndexing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTileFamilyIndexing "article.tex" "fnv1a64:30a62343a512bbdb" with GapTileFamilyIndexing.vocabulary
