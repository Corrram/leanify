import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The exact sequences of a spectral differential.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralDifferentialSequences/article.tex --lean tests/GapSpectralDifferentialSequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralDifferentialSequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralDifferentialSequences "article.tex" "fnv1a64:810ff42f2a0be360" with GapSpectralDifferentialSequences.vocabulary
