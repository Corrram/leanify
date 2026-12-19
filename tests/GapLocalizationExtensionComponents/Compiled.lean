import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a natural transformation extended along a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationExtensionComponents/article.tex --lean tests/GapLocalizationExtensionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationExtensionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationExtensionComponents "article.tex" "fnv1a64:4e0a67f24bfe7ada" with GapLocalizationExtensionComponents.vocabulary
