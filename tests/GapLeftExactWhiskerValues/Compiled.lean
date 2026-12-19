import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows under postcomposition by a left exact functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExactWhiskerValues/article.tex --lean tests/GapLeftExactWhiskerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExactWhiskerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExactWhiskerValues "article.tex" "fnv1a64:93ba03d13c12304c" with GapLeftExactWhiskerValues.vocabulary
