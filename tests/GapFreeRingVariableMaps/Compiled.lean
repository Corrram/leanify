import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Variable maps and polynomial presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeRingVariableMaps/article.tex --lean tests/GapFreeRingVariableMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeRingVariableMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeRingVariableMaps "article.tex" "fnv1a64:2235aa9fe3fea42e" with GapFreeRingVariableMaps.vocabulary
