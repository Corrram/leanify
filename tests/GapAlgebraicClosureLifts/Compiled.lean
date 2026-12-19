import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing algebraic closures.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraicClosureLifts/article.tex --lean tests/GapAlgebraicClosureLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraicClosureLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraicClosureLifts "article.tex" "fnv1a64:6cad5c8642a8c1ad" with GapAlgebraicClosureLifts.vocabulary
