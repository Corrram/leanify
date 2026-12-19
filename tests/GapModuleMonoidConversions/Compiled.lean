import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Internal monoids in modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleMonoidConversions/article.tex --lean tests/GapModuleMonoidConversions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleMonoidConversions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleMonoidConversions "article.tex" "fnv1a64:49f9634280338944" with GapModuleMonoidConversions.vocabulary
