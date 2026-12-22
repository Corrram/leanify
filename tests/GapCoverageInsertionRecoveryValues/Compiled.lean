import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a topology from its coverage.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverageInsertionRecoveryValues/article.tex --lean tests/GapCoverageInsertionRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverageInsertionRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverageInsertionRecoveryValues "article.tex" "fnv1a64:5b901f2fbf784d05" with GapCoverageInsertionRecoveryValues.vocabulary
