import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of mates with bottom conjugate pasting.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareConjugateMatePastingValues/article.tex --lean tests/GapSquareConjugateMatePastingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareConjugateMatePastingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareConjugateMatePastingValues "article.tex" "fnv1a64:7ab12456ea8db060" with GapSquareConjugateMatePastingValues.vocabulary
