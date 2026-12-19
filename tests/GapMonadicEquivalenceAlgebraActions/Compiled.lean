import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Algebra actions transported along an isomorphism of monads.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonadicEquivalenceAlgebraActions/article.tex --lean tests/GapMonadicEquivalenceAlgebraActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonadicEquivalenceAlgebraActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonadicEquivalenceAlgebraActions "article.tex" "fnv1a64:31c70c3c976fd543" with GapMonadicEquivalenceAlgebraActions.vocabulary
