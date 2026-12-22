import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancelling an identity in a morphism of right lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftIdentityCancellationValues/article.tex --lean tests/GapRightLiftIdentityCancellationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftIdentityCancellationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftIdentityCancellationValues "article.tex" "fnv1a64:74373988c7b910fb" with GapRightLiftIdentityCancellationValues.vocabulary
