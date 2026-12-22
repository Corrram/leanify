import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing finite sums by monoid automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapSeriesAutomorphismReindexing/article.tex --lean tests/GapSeriesAutomorphismReindexing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSeriesAutomorphismReindexing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSeriesAutomorphismReindexing "article.tex" "fnv1a64:2c3a660adbb7bac1" with GapSeriesAutomorphismReindexing.vocabulary
