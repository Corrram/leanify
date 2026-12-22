import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a precoverage from its families.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverageFamilyRecoveryValues/article.tex --lean tests/GapPrecoverageFamilyRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverageFamilyRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverageFamilyRecoveryValues "article.tex" "fnv1a64:5f22316a8118b33f" with GapPrecoverageFamilyRecoveryValues.vocabulary
