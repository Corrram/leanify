import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of localized modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedModuleMaps/article.tex --lean tests/GapLocalizedModuleMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedModuleMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedModuleMaps "article.tex" "fnv1a64:6a60c73ce136cd52" with GapLocalizedModuleMaps.vocabulary
