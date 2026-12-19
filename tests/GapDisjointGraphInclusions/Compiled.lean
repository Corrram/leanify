import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusions into disjoint sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointGraphInclusions/article.tex --lean tests/GapDisjointGraphInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointGraphInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointGraphInclusions "article.tex" "fnv1a64:d3b3267ac0c94e71" with GapDisjointGraphInclusions.vocabulary
