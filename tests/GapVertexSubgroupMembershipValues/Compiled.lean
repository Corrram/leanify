import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The vertex subgroup of a subgroupoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapVertexSubgroupMembershipValues/article.tex --lean tests/GapVertexSubgroupMembershipValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVertexSubgroupMembershipValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVertexSubgroupMembershipValues "article.tex" "fnv1a64:0874238aa8e87aea" with GapVertexSubgroupMembershipValues.vocabulary
