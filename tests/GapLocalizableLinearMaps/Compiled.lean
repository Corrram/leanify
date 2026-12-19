import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localization of linear maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizableLinearMaps/article.tex --lean tests/GapLocalizableLinearMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizableLinearMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizableLinearMaps "article.tex" "fnv1a64:b231bf75f8b31d4d" with GapLocalizableLinearMaps.vocabulary
