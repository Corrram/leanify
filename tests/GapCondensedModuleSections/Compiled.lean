import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Locally constant sections of discrete modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapCondensedModuleSections/article.tex --lean tests/GapCondensedModuleSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCondensedModuleSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCondensedModuleSections "article.tex" "fnv1a64:d5be5bb64b73fcca" with GapCondensedModuleSections.vocabulary
