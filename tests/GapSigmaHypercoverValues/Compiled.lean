import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coproducts at level zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapSigmaHypercoverValues/article.tex --lean tests/GapSigmaHypercoverValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSigmaHypercoverValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSigmaHypercoverValues "article.tex" "fnv1a64:64b91abcf03a0ac2" with GapSigmaHypercoverValues.vocabulary
