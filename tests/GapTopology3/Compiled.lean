import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): semicontinuity within a set, one-sided continuity, local extrema, supports, perfect kernels, closed points and properties of topological and ordered spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapTopology3/article.tex --lean tests/GapTopology3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTopology3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTopology3 "article.tex" "fnv1a64:f86fd76d2a4a8c16" with GapTopology3.vocabulary
