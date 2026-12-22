import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Galois groups of cyclotomic polynomials.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclotomicGroupCoordinates/article.tex --lean tests/GapCyclotomicGroupCoordinates/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclotomicGroupCoordinates.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclotomicGroupCoordinates "article.tex" "fnv1a64:31e00a008a179422" with GapCyclotomicGroupCoordinates.vocabulary
