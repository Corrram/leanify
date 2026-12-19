import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of the multifork limit under saturation.
Regenerate the pin with

    lake exe leanify prepare tests/GapSaturatedCoverLimitRecovery/article.tex --lean tests/GapSaturatedCoverLimitRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSaturatedCoverLimitRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSaturatedCoverLimitRecovery "article.tex" "fnv1a64:004006c2db44d22a" with GapSaturatedCoverLimitRecovery.vocabulary
