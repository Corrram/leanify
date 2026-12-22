import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (stage curated of full Mathlib support, batch QC): Dyck words, doubling constants, products of transpositions.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortQC20/article.tex --lean tests/GapSortQC20/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortQC20.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortQC20 "article.tex" "fnv1a64:45d83f9197d26dad" with GapSortQC20.vocabulary
