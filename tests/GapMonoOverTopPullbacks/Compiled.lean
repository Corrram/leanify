import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks of extremal monomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoOverTopPullbacks/article.tex --lean tests/GapMonoOverTopPullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoOverTopPullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoOverTopPullbacks "article.tex" "fnv1a64:5f10c24812ad3217" with GapMonoOverTopPullbacks.vocabulary
