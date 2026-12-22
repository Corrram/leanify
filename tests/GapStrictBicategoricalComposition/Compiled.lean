import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of two arrows under a strict functor of bicategories.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictBicategoricalComposition/article.tex --lean tests/GapStrictBicategoricalComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictBicategoricalComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictBicategoricalComposition "article.tex" "fnv1a64:0dd4015821a17e2e" with GapStrictBicategoricalComposition.vocabulary
