import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverses of bicategorical zigzags.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryZigzagInverses/article.tex --lean tests/GapBicategoryZigzagInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryZigzagInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryZigzagInverses "article.tex" "fnv1a64:522f0a595cb46b67" with GapBicategoryZigzagInverses.vocabulary
