import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness for fixed cones.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalStructures/article.tex --lean tests/GapUniversalStructures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalStructures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalStructures "article.tex" "fnv1a64:7828cf9d49d36d82" with GapUniversalStructures.vocabulary
