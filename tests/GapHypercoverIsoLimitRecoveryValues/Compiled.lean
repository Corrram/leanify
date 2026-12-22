import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a multifork limit along a hypercover isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapHypercoverIsoLimitRecoveryValues/article.tex --lean tests/GapHypercoverIsoLimitRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHypercoverIsoLimitRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHypercoverIsoLimitRecoveryValues "article.tex" "fnv1a64:1794e10574fe6e9a" with GapHypercoverIsoLimitRecoveryValues.vocabulary
