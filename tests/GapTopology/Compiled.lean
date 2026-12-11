import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment C, round 2: further properties of topological and uniform spaces as phrases of types: separation and compactness properties, spectral, Jacobson and noetherian spaces, uniform groups, Lipschitz operations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTopology/article.tex --lean tests/GapTopology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTopology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTopology "article.tex" "fnv1a64:d6afa974d0154867" with GapTopology.vocabulary
