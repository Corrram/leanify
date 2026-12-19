import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free condensed modules and abelian groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeCondensedModules/article.tex --lean tests/GapFreeCondensedModules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeCondensedModules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeCondensedModules "article.tex" "fnv1a64:8c2e06b5a1726c56" with GapFreeCondensedModules.vocabulary
