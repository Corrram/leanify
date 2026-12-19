import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Index sets of coalgebra expansions.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraExpansionIndices/article.tex --lean tests/GapCoalgebraExpansionIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraExpansionIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraExpansionIndices "article.tex" "fnv1a64:34df4dace1c39089" with GapCoalgebraExpansionIndices.vocabulary
