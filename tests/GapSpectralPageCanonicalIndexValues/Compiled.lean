import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The spectral page comparison at its defining indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralPageCanonicalIndexValues/article.tex --lean tests/GapSpectralPageCanonicalIndexValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralPageCanonicalIndexValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralPageCanonicalIndexValues "article.tex" "fnv1a64:f16b87a97038777f" with GapSpectralPageCanonicalIndexValues.vocabulary
