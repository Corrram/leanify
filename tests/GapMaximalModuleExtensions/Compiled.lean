import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a linear map from a maximal extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapMaximalModuleExtensions/article.tex --lean tests/GapMaximalModuleExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMaximalModuleExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMaximalModuleExtensions "article.tex" "fnv1a64:7ccd82c8b74037d4" with GapMaximalModuleExtensions.vocabulary
