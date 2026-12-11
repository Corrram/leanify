import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite-set constructions through finite subsets, objects that Mathlib chooses from a proof, classes of three types as relations of types, vector fields and harmonic functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteAlg2/article.tex --lean tests/GapFiniteAlg2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteAlg2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteAlg2 "article.tex" "fnv1a64:7789ad9eedd18039" with GapFiniteAlg2.vocabulary
