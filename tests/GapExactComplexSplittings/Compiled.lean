import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Obtaining the other half of a splitting.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactComplexSplittings/article.tex --lean tests/GapExactComplexSplittings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactComplexSplittings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactComplexSplittings "article.tex" "fnv1a64:07b0129d31538ca8" with GapExactComplexSplittings.vocabulary
