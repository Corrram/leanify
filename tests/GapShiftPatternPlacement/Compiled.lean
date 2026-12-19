import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Occurrences and exclusions of binary patterns.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftPatternPlacement/article.tex --lean tests/GapShiftPatternPlacement/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftPatternPlacement.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftPatternPlacement "article.tex" "fnv1a64:cc29c26a915b656a" with GapShiftPatternPlacement.vocabulary
