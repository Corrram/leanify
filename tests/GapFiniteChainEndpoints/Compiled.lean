import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite chain endpoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteChainEndpoints/article.tex --lean tests/GapFiniteChainEndpoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteChainEndpoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteChainEndpoints "article.tex" "fnv1a64:83efa4b03c818a86" with GapFiniteChainEndpoints.vocabulary
