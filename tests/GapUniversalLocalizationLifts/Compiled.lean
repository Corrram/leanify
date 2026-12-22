import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A canonical lift to the localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalLocalizationLifts/article.tex --lean tests/GapUniversalLocalizationLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalLocalizationLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalLocalizationLifts "article.tex" "fnv1a64:2f28bd9f12e9181e" with GapUniversalLocalizationLifts.vocabulary
