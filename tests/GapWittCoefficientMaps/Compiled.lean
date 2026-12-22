import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Initial coefficients and shifts of Witt vectors.
Regenerate the pin with

    lake exe leanify prepare tests/GapWittCoefficientMaps/article.tex --lean tests/GapWittCoefficientMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWittCoefficientMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWittCoefficientMaps "article.tex" "fnv1a64:1d23b66f2e341c66" with GapWittCoefficientMaps.vocabulary
