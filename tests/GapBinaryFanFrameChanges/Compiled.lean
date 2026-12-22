import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms of binary fans.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryFanFrameChanges/article.tex --lean tests/GapBinaryFanFrameChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryFanFrameChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryFanFrameChanges "article.tex" "fnv1a64:5083543f84ffb680" with GapBinaryFanFrameChanges.vocabulary
