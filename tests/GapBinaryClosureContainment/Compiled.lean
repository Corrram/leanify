import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal property of binary product closure.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryClosureContainment/article.tex --lean tests/GapBinaryClosureContainment/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryClosureContainment.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryClosureContainment "article.tex" "fnv1a64:4141712289d25453" with GapBinaryClosureContainment.vocabulary
