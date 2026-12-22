import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Principal localizations and numerator systems.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrincipalLocalizationMaps/article.tex --lean tests/GapPrincipalLocalizationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrincipalLocalizationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrincipalLocalizationMaps "article.tex" "fnv1a64:f567df5894998daf" with GapPrincipalLocalizationMaps.vocabulary
