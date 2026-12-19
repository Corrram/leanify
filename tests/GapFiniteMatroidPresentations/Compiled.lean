import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite ground sets and finite subsets.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteMatroidPresentations/article.tex --lean tests/GapFiniteMatroidPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteMatroidPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteMatroidPresentations "article.tex" "fnv1a64:2c840a90b0dcbdf7" with GapFiniteMatroidPresentations.vocabulary
