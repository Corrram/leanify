import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of product functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapFamilyComponents/article.tex --lean tests/GapFamilyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFamilyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFamilyComponents "article.tex" "fnv1a64:c7c799ed181f8f48" with GapFamilyComponents.vocabulary
