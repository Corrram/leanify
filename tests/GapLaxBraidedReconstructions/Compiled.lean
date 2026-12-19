import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lax braided functor comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxBraidedReconstructions/article.tex --lean tests/GapLaxBraidedReconstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxBraidedReconstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxBraidedReconstructions "article.tex" "fnv1a64:2c83825632d3f144" with GapLaxBraidedReconstructions.vocabulary
