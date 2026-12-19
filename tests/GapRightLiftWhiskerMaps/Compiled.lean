import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering a right lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftWhiskerMaps/article.tex --lean tests/GapRightLiftWhiskerMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftWhiskerMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftWhiskerMaps "article.tex" "fnv1a64:6905aba6ff8a0df2" with GapRightLiftWhiskerMaps.vocabulary
