import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward component of a lifted bifunctor isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorLocalizationIsoMaps/article.tex --lean tests/GapBifunctorLocalizationIsoMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorLocalizationIsoMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorLocalizationIsoMaps "article.tex" "fnv1a64:02fdb6e0d961460d" with GapBifunctorLocalizationIsoMaps.vocabulary
