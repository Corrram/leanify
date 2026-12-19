import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Automorphisms of direct limits.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupLimitSymmetries/article.tex --lean tests/GapGroupLimitSymmetries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupLimitSymmetries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupLimitSymmetries "article.tex" "fnv1a64:22d0d55b42f6bb9a" with GapGroupLimitSymmetries.vocabulary
