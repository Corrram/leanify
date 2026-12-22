import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An element of a Boolean algebra meets its complement in the least element.
Regenerate the pin with

    lake exe leanify prepare tests/GapBooleanComplementIntersection/article.tex --lean tests/GapBooleanComplementIntersection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBooleanComplementIntersection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBooleanComplementIntersection "article.tex" "fnv1a64:efcaad88f0f821dd" with GapBooleanComplementIntersection.vocabulary
