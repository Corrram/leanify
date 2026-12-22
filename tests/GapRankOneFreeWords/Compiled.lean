import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Powers of the generator of a free group of rank one.
Regenerate the pin with

    lake exe leanify prepare tests/GapRankOneFreeWords/article.tex --lean tests/GapRankOneFreeWords/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRankOneFreeWords.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRankOneFreeWords "article.tex" "fnv1a64:ccd90f5b9d159315" with GapRankOneFreeWords.vocabulary
