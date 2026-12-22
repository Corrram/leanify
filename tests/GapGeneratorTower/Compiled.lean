import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generators in an algebra tower.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratorTower/article.tex --lean tests/GapGeneratorTower/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratorTower.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratorTower "article.tex" "fnv1a64:2ee224f956aa41b0" with GapGeneratorTower.vocabulary
