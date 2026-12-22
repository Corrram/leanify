import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inductive fixed points with parameters.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortedQuotientFixedData/article.tex --lean tests/GapSortedQuotientFixedData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortedQuotientFixedData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortedQuotientFixedData "article.tex" "fnv1a64:c7d3c49154cfeb01" with GapSortedQuotientFixedData.vocabulary
