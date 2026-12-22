import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Successor maps of the functor of a sequence.
Regenerate the pin with

    lake exe leanify prepare tests/GapSequenceFunctorSuccessorValues/article.tex --lean tests/GapSequenceFunctorSuccessorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSequenceFunctorSuccessorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSequenceFunctorSuccessorValues "article.tex" "fnv1a64:b9b7f5b6dd16b35e" with GapSequenceFunctorSuccessorValues.vocabulary
