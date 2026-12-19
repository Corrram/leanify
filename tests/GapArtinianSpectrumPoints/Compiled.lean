import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prime and maximal ideals of Artinian rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapArtinianSpectrumPoints/article.tex --lean tests/GapArtinianSpectrumPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArtinianSpectrumPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArtinianSpectrumPoints "article.tex" "fnv1a64:d937f2d7a51680f9" with GapArtinianSpectrumPoints.vocabulary
