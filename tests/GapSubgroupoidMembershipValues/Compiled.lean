import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in the set of arrows of a subgroupoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubgroupoidMembershipValues/article.tex --lean tests/GapSubgroupoidMembershipValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubgroupoidMembershipValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubgroupoidMembershipValues "article.tex" "fnv1a64:1fda211b4251d17e" with GapSubgroupoidMembershipValues.vocabulary
