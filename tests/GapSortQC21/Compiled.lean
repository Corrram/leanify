import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (stage curated of full Mathlib support, batch QC): first-order languages, theories, structures and formulas.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortQC21/article.tex --lean tests/GapSortQC21/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortQC21.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortQC21 "article.tex" "fnv1a64:5004a575426af117" with GapSortQC21.vocabulary
