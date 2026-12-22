import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A covering family pulled back from the left factor.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroHypercoverLeftPullbackValues/article.tex --lean tests/GapZeroHypercoverLeftPullbackValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroHypercoverLeftPullbackValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroHypercoverLeftPullbackValues "article.tex" "fnv1a64:cd95b73d6e42843a" with GapZeroHypercoverLeftPullbackValues.vocabulary
