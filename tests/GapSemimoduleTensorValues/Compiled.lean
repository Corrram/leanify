import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pure tensor associators and tensor lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemimoduleTensorValues/article.tex --lean tests/GapSemimoduleTensorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemimoduleTensorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemimoduleTensorValues "article.tex" "fnv1a64:7a93063bbc28e289" with GapSemimoduleTensorValues.vocabulary
