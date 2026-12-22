import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the functor uniqueness comparison for localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorUniquenessLocalizationRecoveries/article.tex --lean tests/GapFunctorUniquenessLocalizationRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorUniquenessLocalizationRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorUniquenessLocalizationRecoveries "article.tex" "fnv1a64:e5344bb7f9701f3f" with GapFunctorUniquenessLocalizationRecoveries.vocabulary
