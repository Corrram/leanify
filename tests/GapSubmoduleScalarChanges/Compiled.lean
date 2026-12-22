import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localized submodules over the base and localized rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmoduleScalarChanges/article.tex --lean tests/GapSubmoduleScalarChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmoduleScalarChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmoduleScalarChanges "article.tex" "fnv1a64:2b9df7a4c2fb1b81" with GapSubmoduleScalarChanges.vocabulary
