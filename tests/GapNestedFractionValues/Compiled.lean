import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Nested evaluation of generalized continued fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedFractionValues/article.tex --lean tests/GapNestedFractionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedFractionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedFractionValues "article.tex" "fnv1a64:b2656db1b560f95c" with GapNestedFractionValues.vocabulary
