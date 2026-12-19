import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison of a lifted bifunctor with its original bifunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorLocalizationLiftIso/article.tex --lean tests/GapBifunctorLocalizationLiftIso/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorLocalizationLiftIso.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorLocalizationLiftIso "article.tex" "fnv1a64:4744360b4ad8385b" with GapBifunctorLocalizationLiftIso.vocabulary
