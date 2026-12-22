import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Automorphisms and restrictions.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompatibleFamilies/article.tex --lean tests/GapCompatibleFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompatibleFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompatibleFamilies "article.tex" "fnv1a64:992d96f7f8f7a45b" with GapCompatibleFamilies.vocabulary
