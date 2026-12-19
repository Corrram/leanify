import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the dense subsite equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseRestrictionEquivalences/article.tex --lean tests/GapDenseRestrictionEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseRestrictionEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseRestrictionEquivalences "article.tex" "fnv1a64:a8715dcde751eea2" with GapDenseRestrictionEquivalences.vocabulary
