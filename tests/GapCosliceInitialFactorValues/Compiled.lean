import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring the coslice forgetful functor through an initial coslice.
Regenerate the pin with

    lake exe leanify prepare tests/GapCosliceInitialFactorValues/article.tex --lean tests/GapCosliceInitialFactorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCosliceInitialFactorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCosliceInitialFactorValues "article.tex" "fnv1a64:f88dac6bafd22feb" with GapCosliceInitialFactorValues.vocabulary
