import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fully invariant submodules and isotypic components.
Regenerate the pin with

    lake exe leanify prepare tests/GapInvariantModuleChoices/article.tex --lean tests/GapInvariantModuleChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInvariantModuleChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInvariantModuleChoices "article.tex" "fnv1a64:eba4788a0e8a5d50" with GapInvariantModuleChoices.vocabulary
