import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (stage curated of full Mathlib support, batch QC): subgraphs of simple graphs and matchings.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortQC12/article.tex --lean tests/GapSortQC12/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortQC12.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortQC12 "article.tex" "fnv1a64:78bd9d38c5d4c9d7" with GapSortQC12.vocabulary
