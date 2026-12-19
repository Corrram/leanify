import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cycles of a spectral page complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralCycleIdentifications/article.tex --lean tests/GapSpectralCycleIdentifications/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralCycleIdentifications.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralCycleIdentifications "article.tex" "fnv1a64:506187b14d511707" with GapSpectralCycleIdentifications.vocabulary
