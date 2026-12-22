import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subgroups and intermediate fields of cyclotomic extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapCharacterSubgroupModels/article.tex --lean tests/GapCharacterSubgroupModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCharacterSubgroupModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCharacterSubgroupModels "article.tex" "fnv1a64:23cb184c2e77718a" with GapCharacterSubgroupModels.vocabulary
