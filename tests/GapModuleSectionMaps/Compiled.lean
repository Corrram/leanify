import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections of a composite module map.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSectionMaps/article.tex --lean tests/GapModuleSectionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSectionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSectionMaps "article.tex" "fnv1a64:00b853386e9a6670" with GapModuleSectionMaps.vocabulary
