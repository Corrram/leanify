import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping out of two-term complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoTermComplexMaps/article.tex --lean tests/GapTwoTermComplexMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoTermComplexMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoTermComplexMaps "article.tex" "fnv1a64:a75616229eb858c7" with GapTwoTermComplexMaps.vocabulary
