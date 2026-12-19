import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components and universal properties for monad algebra diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraLiftedLimitValues/article.tex --lean tests/GapAlgebraLiftedLimitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraLiftedLimitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraLiftedLimitValues "article.tex" "fnv1a64:90303e3828bf60ca" with GapAlgebraLiftedLimitValues.vocabulary
