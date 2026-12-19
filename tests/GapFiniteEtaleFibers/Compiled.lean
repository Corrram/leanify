import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite etale fibers over a separably closed field.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteEtaleFibers/article.tex --lean tests/GapFiniteEtaleFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteEtaleFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteEtaleFibers "article.tex" "fnv1a64:aff0372f40598d91" with GapFiniteEtaleFibers.vocabulary
