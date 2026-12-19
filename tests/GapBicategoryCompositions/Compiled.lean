import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition in hom categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryCompositions/article.tex --lean tests/GapBicategoryCompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryCompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryCompositions "article.tex" "fnv1a64:5d66df32ef5f04ee" with GapBicategoryCompositions.vocabulary
