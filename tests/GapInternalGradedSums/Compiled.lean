import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graded direct sums and product spectra.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalGradedSums/article.tex --lean tests/GapInternalGradedSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalGradedSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalGradedSums "article.tex" "fnv1a64:ecf8fbdb9bc44be1" with GapInternalGradedSums.vocabulary
