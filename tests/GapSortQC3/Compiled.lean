import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (stage curated of full Mathlib support, batch QC): cardinals and ordinals: alephs, beths, regular and inaccessible cardinals, cardinal ranks and degrees, categories with a regular cardinal.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortQC3/article.tex --lean tests/GapSortQC3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortQC3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortQC3 "article.tex" "fnv1a64:35b4a86a7e7de25b" with GapSortQC3.vocabulary
