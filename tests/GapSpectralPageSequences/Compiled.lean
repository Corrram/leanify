import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exact sequences for the page of a spectral object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralPageSequences/article.tex --lean tests/GapSpectralPageSequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralPageSequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralPageSequences "article.tex" "fnv1a64:d33551a16bdf4a78" with GapSpectralPageSequences.vocabulary
