import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting refinements to an intersection of covering families.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverIntersectionLiftValues/article.tex --lean tests/GapPrecoverIntersectionLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverIntersectionLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverIntersectionLiftValues "article.tex" "fnv1a64:c472a23e6dbef201" with GapPrecoverIntersectionLiftValues.vocabulary
