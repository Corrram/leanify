import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Internal homs of light condensed modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapLightModulePoints/article.tex --lean tests/GapLightModulePoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLightModulePoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLightModulePoints "article.tex" "fnv1a64:6be7193c47451b2d" with GapLightModulePoints.vocabulary
