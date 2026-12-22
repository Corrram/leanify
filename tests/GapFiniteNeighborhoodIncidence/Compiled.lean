import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Only finitely many sets meet the selected basic neighborhood of a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteNeighborhoodIncidence/article.tex --lean tests/GapFiniteNeighborhoodIncidence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteNeighborhoodIncidence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteNeighborhoodIncidence "article.tex" "fnv1a64:e2e1e007085e0374" with GapFiniteNeighborhoodIncidence.vocabulary
