import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integer multiples and inverses in Ore localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapOreLocalizationScaling/article.tex --lean tests/GapOreLocalizationScaling/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOreLocalizationScaling.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOreLocalizationScaling "article.tex" "fnv1a64:7ff4e61dcfd116b4" with GapOreLocalizationScaling.vocabulary
