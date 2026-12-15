import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (stage curated of full Mathlib support, batch QC): the sets of a model of ZFC.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortQC8/article.tex --lean tests/GapSortQC8/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortQC8.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortQC8 "article.tex" "fnv1a64:2ee3ad91c22699b8" with GapSortQC8.vocabulary
