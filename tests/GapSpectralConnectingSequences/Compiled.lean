import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Connecting sequences of a spectral object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralConnectingSequences/article.tex --lean tests/GapSpectralConnectingSequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralConnectingSequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralConnectingSequences "article.tex" "fnv1a64:2e2f2eff9bf7a068" with GapSpectralConnectingSequences.vocabulary
