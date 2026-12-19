import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Truncation and lexicographic order.
Regenerate the pin with

    lake exe leanify prepare tests/GapSeriesSupports/article.tex --lean tests/GapSeriesSupports/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSeriesSupports.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSeriesSupports "article.tex" "fnv1a64:a6a6644f46838040" with GapSeriesSupports.vocabulary
