import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise comparison of right extensions on localized objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLocalizedPointwiseValues/article.tex --lean tests/GapRightLocalizedPointwiseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLocalizedPointwiseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLocalizedPointwiseValues "article.tex" "fnv1a64:77ba12908b96a8fc" with GapRightLocalizedPointwiseValues.vocabulary
