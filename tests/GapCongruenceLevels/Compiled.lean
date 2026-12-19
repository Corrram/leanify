import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Congruence groups at positive level.
Regenerate the pin with

    lake exe leanify prepare tests/GapCongruenceLevels/article.tex --lean tests/GapCongruenceLevels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCongruenceLevels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCongruenceLevels "article.tex" "fnv1a64:922e8749053b4ba3" with GapCongruenceLevels.vocabulary
