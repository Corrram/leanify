import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment C, round 2: subsets, points and maps of topological spaces (separation of sets, sequential closure, components, semicontinuity at a point), and sets of a real normed space (star-convex, strictly convex, balanced and absorbent sets, the gauge).
Regenerate the pin with

    lake exe leanify prepare tests/GapConvex/article.tex --lean tests/GapConvex/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConvex.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConvex "article.tex" "fnv1a64:d6df56a182089833" with GapConvex.vocabulary
