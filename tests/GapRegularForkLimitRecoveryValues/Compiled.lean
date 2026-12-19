import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of the equalizer limit from the covering sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularForkLimitRecoveryValues/article.tex --lean tests/GapRegularForkLimitRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularForkLimitRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularForkLimitRecoveryValues "article.tex" "fnv1a64:46b5d2136993815f" with GapRegularForkLimitRecoveryValues.vocabulary
