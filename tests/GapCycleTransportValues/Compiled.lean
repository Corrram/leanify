import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting cycles and deleting points.
Regenerate the pin with

    lake exe leanify prepare tests/GapCycleTransportValues/article.tex --lean tests/GapCycleTransportValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCycleTransportValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCycleTransportValues "article.tex" "fnv1a64:dcd9f8bdb0678cf3" with GapCycleTransportValues.vocabulary
