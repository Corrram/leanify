import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing spectral objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapReindexedSpectralObjects/article.tex --lean tests/GapReindexedSpectralObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReindexedSpectralObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReindexedSpectralObjects "article.tex" "fnv1a64:58cf55cfbabdb236" with GapReindexedSpectralObjects.vocabulary
