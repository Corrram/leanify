import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering a morphism of right lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftWhiskerUnderlyingMaps/article.tex --lean tests/GapRightLiftWhiskerUnderlyingMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftWhiskerUnderlyingMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftWhiskerUnderlyingMaps "article.tex" "fnv1a64:2ca502ef89940f36" with GapRightLiftWhiskerUnderlyingMaps.vocabulary
