import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): shelves, racks and quandles, torsors and action sets, modules,
algebras and Lie algebras over a ring of the article, and elements of monoids (regular, central,
additive units) (segment B).
Regenerate the pin with

    lake exe leanify prepare tests/GapActions/article.tex --lean tests/GapActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActions "article.tex" "fnv1a64:a55fceb699a0bd02" with GapActions.vocabulary
