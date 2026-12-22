import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical zero morphism in an abelian category presented without an additive structure absorbs postcomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianZeroComposition/article.tex --lean tests/GapAbelianZeroComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianZeroComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianZeroComposition "article.tex" "fnv1a64:81f0fa9cd5762cc8" with GapAbelianZeroComposition.vocabulary
