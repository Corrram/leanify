import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral bases of cyclotomic fields.
Regenerate the pin with

    lake exe leanify prepare tests/GapCyclotomicIntegers/article.tex --lean tests/GapCyclotomicIntegers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCyclotomicIntegers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCyclotomicIntegers "article.tex" "fnv1a64:b6d7aa67cb0132fb" with GapCyclotomicIntegers.vocabulary
