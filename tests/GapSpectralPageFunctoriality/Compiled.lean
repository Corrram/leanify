import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality of the spectral page.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralPageFunctoriality/article.tex --lean tests/GapSpectralPageFunctoriality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralPageFunctoriality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralPageFunctoriality "article.tex" "fnv1a64:8b8c4454c02c7e60" with GapSpectralPageFunctoriality.vocabulary
