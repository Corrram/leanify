import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The connecting morphism of the spectral object of a t structure.
Regenerate the pin with

    lake exe leanify prepare tests/GapTruncationSpectralObjectBoundaries/article.tex --lean tests/GapTruncationSpectralObjectBoundaries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTruncationSpectralObjectBoundaries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTruncationSpectralObjectBoundaries "article.tex" "fnv1a64:25be41c90e903dc1" with GapTruncationSpectralObjectBoundaries.vocabulary
