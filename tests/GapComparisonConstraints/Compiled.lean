import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constraints for composition and identities.
Regenerate the pin with

    lake exe leanify prepare tests/GapComparisonConstraints/article.tex --lean tests/GapComparisonConstraints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComparisonConstraints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComparisonConstraints "article.tex" "fnv1a64:6f056cde93d37345" with GapComparisonConstraints.vocabulary
