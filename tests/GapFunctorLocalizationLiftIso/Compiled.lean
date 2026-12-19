import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison of a lifted functor with its original functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorLocalizationLiftIso/article.tex --lean tests/GapFunctorLocalizationLiftIso/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorLocalizationLiftIso.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorLocalizationLiftIso "article.tex" "fnv1a64:698c13f43a53ef5f" with GapFunctorLocalizationLiftIso.vocabulary
