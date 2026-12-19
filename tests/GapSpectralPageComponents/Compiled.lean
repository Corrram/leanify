import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Spectral sequence page components.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralPageComponents/article.tex --lean tests/GapSpectralPageComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralPageComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralPageComponents "article.tex" "fnv1a64:9ba8e6e41cf0f1e6" with GapSpectralPageComponents.vocabulary
