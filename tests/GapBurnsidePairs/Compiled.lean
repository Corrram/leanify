import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fixed points and orbits in Burnside’s lemma.
Regenerate the pin with

    lake exe leanify prepare tests/GapBurnsidePairs/article.tex --lean tests/GapBurnsidePairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBurnsidePairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBurnsidePairs "article.tex" "fnv1a64:de78d7ca48e77a6d" with GapBurnsidePairs.vocabulary
