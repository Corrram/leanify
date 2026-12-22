import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposing a morphism to a family of sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapSectionAdjunctionMaps/article.tex --lean tests/GapSectionAdjunctionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSectionAdjunctionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSectionAdjunctionMaps "article.tex" "fnv1a64:36a8c300014ac619" with GapSectionAdjunctionMaps.vocabulary
