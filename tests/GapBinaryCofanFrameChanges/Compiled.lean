import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms of binary cofans.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryCofanFrameChanges/article.tex --lean tests/GapBinaryCofanFrameChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryCofanFrameChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryCofanFrameChanges "article.tex" "fnv1a64:c4469bbb55cd5790" with GapBinaryCofanFrameChanges.vocabulary
