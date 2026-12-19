import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of external product extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapExternalProductExtensionUnits/article.tex --lean tests/GapExternalProductExtensionUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExternalProductExtensionUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExternalProductExtensionUnits "article.tex" "fnv1a64:4ea8f0624e8cb6b9" with GapExternalProductExtensionUnits.vocabulary
