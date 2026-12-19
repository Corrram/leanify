import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Left component of an isomorphism assembled on a sum of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumNaturalIsoLeftValues/article.tex --lean tests/GapSumNaturalIsoLeftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumNaturalIsoLeftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumNaturalIsoLeftValues "article.tex" "fnv1a64:b402a27fb83660d1" with GapSumNaturalIsoLeftValues.vocabulary
