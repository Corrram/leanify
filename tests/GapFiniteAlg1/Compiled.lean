import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite-set constructions through finite subsets, objects that Mathlib chooses from a proof, classes of three types as relations of types, vector fields and harmonic functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteAlg1/article.tex --lean tests/GapFiniteAlg1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteAlg1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteAlg1 "article.tex" "fnv1a64:07206cc19251097a" with GapFiniteAlg1.vocabulary
