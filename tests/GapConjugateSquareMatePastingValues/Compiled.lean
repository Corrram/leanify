import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of mates with top conjugate pasting.
Regenerate the pin with

    lake exe leanify prepare tests/GapConjugateSquareMatePastingValues/article.tex --lean tests/GapConjugateSquareMatePastingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConjugateSquareMatePastingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConjugateSquareMatePastingValues "article.tex" "fnv1a64:cff74a574a79ff82" with GapConjugateSquareMatePastingValues.vocabulary
