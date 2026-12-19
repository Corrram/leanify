import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness after applying a terminal object preserving functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalFunctorArrowValues/article.tex --lean tests/GapTerminalFunctorArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalFunctorArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalFunctorArrowValues "article.tex" "fnv1a64:b5f822980db9f7dc" with GapTerminalFunctorArrowValues.vocabulary
