import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps of localized module sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalSectionMaps/article.tex --lean tests/GapLocalSectionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalSectionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalSectionMaps "article.tex" "fnv1a64:c1849af4e6a89498" with GapLocalSectionMaps.vocabulary
