import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representing coinductive fixed points.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortedQuotientCofixData/article.tex --lean tests/GapSortedQuotientCofixData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortedQuotientCofixData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortedQuotientCofixData "article.tex" "fnv1a64:bd564146299d75b1" with GapSortedQuotientCofixData.vocabulary
