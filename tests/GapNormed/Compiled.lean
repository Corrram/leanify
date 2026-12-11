import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment C, round 2: measurable structures on lattices, bornologies and bounded operations, convexity of normed spaces, normed affine spaces, and actions on spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormed/article.tex --lean tests/GapNormed/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormed.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormed "article.tex" "fnv1a64:76a37eeaa6f524bc" with GapNormed.vocabulary
