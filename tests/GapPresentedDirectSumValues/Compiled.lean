import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Direct sum generators.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentedDirectSumValues/article.tex --lean tests/GapPresentedDirectSumValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentedDirectSumValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentedDirectSumValues "article.tex" "fnv1a64:7b5eb4c162d16c1a" with GapPresentedDirectSumValues.vocabulary
