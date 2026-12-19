import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks of constructible subsets of spectra.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstructibleSetPullbacks/article.tex --lean tests/GapConstructibleSetPullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstructibleSetPullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstructibleSetPullbacks "article.tex" "fnv1a64:827c33e3939d632e" with GapConstructibleSetPullbacks.vocabulary
