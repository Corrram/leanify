import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing the two quadrants.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralQuadrantEntries/article.tex --lean tests/GapSpectralQuadrantEntries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralQuadrantEntries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralQuadrantEntries "article.tex" "fnv1a64:09545ecc222d1a10" with GapSpectralQuadrantEntries.vocabulary
