import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Characters, partitions and coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoefficientMaps/article.tex --lean tests/GapCoefficientMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoefficientMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoefficientMaps "article.tex" "fnv1a64:f0ca2bce4468857c" with GapCoefficientMaps.vocabulary
