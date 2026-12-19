import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generators of dihedral and dicyclic groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapDihedralAndDicyclicPowers/article.tex --lean tests/GapDihedralAndDicyclicPowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDihedralAndDicyclicPowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDihedralAndDicyclicPowers "article.tex" "fnv1a64:18f2fc90d3e06cf7" with GapDihedralAndDicyclicPowers.vocabulary
