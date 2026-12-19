import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting a complex into a full subcategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapTermwisePropertyMaps/article.tex --lean tests/GapTermwisePropertyMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTermwisePropertyMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTermwisePropertyMaps "article.tex" "fnv1a64:46704679191466f3" with GapTermwisePropertyMaps.vocabulary
