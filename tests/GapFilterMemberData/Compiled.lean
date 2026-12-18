import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Refining members of an indexed filter base.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilterMemberData/article.tex --lean tests/GapFilterMemberData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilterMemberData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilterMemberData "article.tex" "fnv1a64:f15fd91ba46fde7c" with GapFilterMemberData.vocabulary
