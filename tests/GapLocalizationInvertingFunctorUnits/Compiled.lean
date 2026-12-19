import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse unit of the localization inverting functor equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationInvertingFunctorUnits/article.tex --lean tests/GapLocalizationInvertingFunctorUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationInvertingFunctorUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationInvertingFunctorUnits "article.tex" "fnv1a64:ec9b7a42fe02c123" with GapLocalizationInvertingFunctorUnits.vocabulary
